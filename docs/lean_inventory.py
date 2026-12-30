# SPDX-License-Identifier: 0BSD
"""One source inventory shared by the CI auditor and public catalog."""
import hashlib
import re

def uncomment(text):
    """Remove Lean nested block/line comments while preserving source line numbers."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            out.extend("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.extend(" " * (j-i))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)

def inventory(root, file):
    data = (root / file).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    scope = []
    for n, raw in enumerate(uncomment(data.decode()).splitlines(), 1):
        line = raw.strip()
        ns = re.match(r"^namespace\s+(\S+)", line)
        section = re.match(r"^(?:noncomputable\s+)?section(?:\s+(\S+))?$", line)
        if ns:
            scope.append(("namespace", ns.group(1)))
        elif section:
            scope.append(("section", section.group(1) or ""))
        elif re.match(r"^end(?:\s|$)", line):
            if scope:
                scope.pop()
        else:
            decl = re.match(r"^(?:@\[[^\]]+\]\s*)?(?:(?:public|protected|noncomputable)\s+)*"
                            r"(theorem|lemma|def)\s+([^\s({:\[]+)", line)
            if not decl:
                continue
            kind, short = decl.groups()
            prefix = ".".join(name for kind_, name in scope if kind_ == "namespace")
            name = prefix + "." + short if prefix else short
            yield {"name": name, "kind": kind, "file": file, "line": n,
                   "sourceSHA256": digest, "statementExcerpt": line[:200]}
