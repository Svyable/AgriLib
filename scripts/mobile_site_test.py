# SPDX-License-Identifier: 0BSD
"""Smoke-test the exact static artifact, including narrow touch viewports.

Run against a locally prepared Pages folder: python scripts/mobile_site_test.py DIRECTORY
Requires Playwright and its installed Chromium (or Chrome on PATH).
"""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
import shutil
import subprocess
import sys
from playwright.sync_api import sync_playwright, expect

PAGES = ['', 'tasks/', 'report-budget.html', 'reservoir.html', 'yield.html', 'seed.html']


def check_once(locator, name):
    style = locator.evaluate("""e => {
        const c = getComputedStyle(e);
        return [c.animationName, c.animationDuration, c.animationIterationCount];
    }""")
    assert style[0] == name and style[2] == "1", style
    assert style[1].endswith("s") and 0 < float(style[1][:-1]) < 5, style

def check_off(locator):
    assert locator.evaluate("e => getComputedStyle(e).animationName") == "none"

def check_home_motion(page, width):
    mark = page.locator("header .brand .mark")
    expect(mark).to_be_visible()
    assert mark.evaluate("e => e.complete && e.naturalWidth > 0")
    expect(page.locator(".landscape svg")).to_be_visible()
    trace = page.locator(".reservoir-ripple")
    check_once(trace, "reservoir-shimmer")
    page.emulate_media(reduced_motion="reduce")
    check_off(trace)
    expect(page.locator(".landscape svg")).to_be_visible()
    assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
    page.emulate_media(reduced_motion="no-preference")

def check_mark_motion(browser, url):
    page = browser.new_page(reduced_motion="no-preference")
    try:
        page.goto(url + "mark.svg")
        trace = page.locator(".stem-light")
        check_once(trace, "stem-trace")
        page.emulate_media(reduced_motion="reduce")
        check_off(trace)
        assert page.locator("svg").count() == 1
    finally:
        page.close()

def check_page(page, url, path, width):
    errors = []
    page.on("pageerror", lambda error: errors.append(error))
    page.goto(url + path)
    page.wait_for_load_state("networkidle")
    assert page.evaluate("document.documentElement.clientWidth") == width
    assert page.evaluate("document.documentElement.scrollWidth") <= width + 1, (path, width, "document overflow")
    if path == "":
        check_home_motion(page, width)
    if path == "seed.html":
        expect(page.locator("#need")).to_have_text("500")
        expect(page.locator("#alone")).to_have_text("250")
        expect(page.locator("#established")).to_have_text("100")
        page.locator("#apply").click()
        expect(page.locator("#established")).to_have_text("200")
        page.locator("#lower").click()
        expect(page.locator("#established")).to_have_text("199.6")
        page.locator("#s").fill("0")
        expect(page.locator("#need")).to_have_text("None")
        expect(page.locator("#apply")).to_be_disabled()
        page.locator("#target").fill("0")
        expect(page.locator("#need")).to_have_text("0")
        page.locator("#trial").fill("-1")
        expect(page.locator("#error")).to_be_visible()
        expect(page.locator("#results")).to_be_hidden()
        page.locator("#reset").click()
        expect(page.locator("#need")).to_have_text("500")
        assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
        assert not errors, errors
        return
    if path == "yield.html":
        def check_yield(minimum, harvest):
            expect(page.locator("#out")).to_be_visible()
            expect(page.locator("#error")).to_be_hidden()
            expect(page.locator("#minimum")).to_have_text(minimum)
            expect(page.locator("#harvest")).to_have_text(harvest)
            assert page.evaluate("document.documentElement.scrollWidth") <= width + 1, (path, width, "yield overflow")

        check_yield("6", "18")
        expect(page.locator("#verdict")).to_contain_text("2 units/ha short")
        page.locator("#preset").select_option("limit")
        check_yield("None", "28.8")
        expect(page.locator("#verdict")).to_contain_text("asymptote")
        page.locator("#preset").select_option("tied")
        check_yield("6", "21.6")
        expect(page.locator("#binding")).to_contain_text("water, nutrients")
        page.locator("#half").fill("0")
        expect(page.locator("#error")).to_be_visible()
        expect(page.locator("#error")).to_contain_text("positive")
        expect(page.locator("#out")).to_be_hidden()
        assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
        page.locator("#reset").click()
        check_yield("6", "18")
        expect(page.locator("#half")).to_have_value("4")
        expect(page.locator("#preset")).to_have_value("default")
        expect(page.locator('#model a[href="./?q=marketable_target_iff#catalog"]')).to_be_visible()
        assert not errors, errors
        return
    if path == "reservoir.html":
        expect(page.locator("#need")).to_have_text("5")
        expect(page.locator("#tank")).to_have_text("12")
        expect(page.locator("#result")).to_contain_text("date 4")
        page.locator("#fit").click()
        expect(page.locator("#verdict")).to_contain_text("Feasible")
        page.locator("#budget").fill("2")
        expect(page.locator("#tank")).to_have_text("15")
        page.locator("#mode").select_option("opening")
        expect(page.locator("#scenario")).to_contain_text("Dates 1–4 · stress on 3, 4")
        page.locator("#calendar").fill("0,9,2\n0,6,1\n0,5,1")
        expect(page.locator("#need")).to_have_text("11")
        page.locator("#calendar").fill("1,2,-1")
        expect(page.locator("#error")).to_be_visible()
        expect(page.locator("#save")).to_be_disabled()
        page.locator("#reset").click()
        with page.expect_download() as saved:
            page.locator("#save").click()
        import json
        report = json.loads(saved.value.path().read_text())
        assert report["unit"] == "litres" and report["tank"]["total"] == 12000
        assert report["path"][-1]["short"] == 1000 and not report["feasible"]
        assert not errors, errors
        assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
        return
    if path == "report-budget.html":
        expect(page.locator("#reserve")).to_have_text("1")
        expect(page.locator("#net")).to_have_text("3.2")
        expect(page.locator("#risk")).to_have_text("25%")
        page.locator("#rate").fill("30")
        expect(page.locator("#reserve")).to_have_text("0")
        page.locator("#rate").fill("3")
        expect(page.locator("#reserve")).to_have_text("5")
        page.locator("#rate").fill("4")
        page.locator("#cash1").fill("1.2")
        expect(page.locator("#risk")).to_have_text("0%")
        page.locator("#cash1").fill("1.19")
        expect(page.locator("#risk")).to_have_text("25%")
        expect(page.locator("#price")).to_have_text("0.3")
        expect(page.locator("#funded")).to_have_text("50%")
        expect(page.locator("#verdict")).to_contain_text("unavoidable")
        page.locator("#exit").click()
        expect(page.locator("#price")).to_have_text("0.45")
        page.locator("#freeze").click()
        expect(page.locator("#price")).to_have_text("None")
        page.locator("#ration").click()
        expect(page.locator("#trialResult")).to_contain_text("-0.24")
        page.locator("#switchFee").click()
        fee = page.locator("#designs tr").first.locator("td").nth(2)
        expect(fee).to_have_text("0.3 / 0.5")
        page.locator("#capacity").fill("87")
        expect(fee).to_have_text("0.5")
        page.locator("#capacity").fill("88")
        expect(fee).to_have_text("0.3")
        assert not errors, errors
        return
    footer = page.locator("footer a.liblib-link")
    expect(footer).to_be_visible()
    if path == "":
        expect(footer).to_have_attribute("href", "https://svyable.github.io/LibLib/galaxy/")
        expect(footer).to_have_text("Explore the Svyable galaxy")
        project_links = page.locator("footer .project-links a")
        assert project_links.all_text_contents() == ["Source", "Sven Hardy Benson", "Explore the Svyable galaxy"]
        assert project_links.evaluate_all("nodes => nodes.map(a => a.href)") == [
            "https://github.com/Svyable/AgriLib",
            "https://github.com/Svyable",
            "https://svyable.github.io/LibLib/galaxy/",
        ]
        for link in project_links.all():
            expect(link).to_be_visible()
            assert link.bounding_box()["height"] >= 43
    else:
        expect(footer).to_have_attribute("href", "https://svyable.github.io/LibLib/")
        expect(footer).to_have_text("Explore LibLib ↗")
    assert footer.bounding_box()["height"] >= 43
    links = page.locator("header nav a, .nav nav a")
    assert links.count() >= 3
    for link in links.all():
        expect(link).to_be_visible()
        if width < 500:
            assert link.bounding_box()["height"] >= 43, link.inner_text()
    if path == "":
        expect(page.locator(".theorem").first).to_be_visible()
        page.locator("#theorem-search").fill("shortage")
        expect(page.locator("#catalog-count")).not_to_have_text("Catalog unavailable")
        expect(page.locator(".theorem").first).to_be_visible()
        page.locator("#theorem-search").press("Escape")
        page.locator("#theorem-search").fill("AgriLibTest.Nutrition")
        page.locator("#theorem-role").select_option("regression-theorem")
        expect(page.locator(".theorem .theorem-status").first).to_contain_text("REGRESSION PROOF")
        page.locator("#catalog-clear").click()
        expect(page.locator("#theorem-role")).to_have_value("")
        page.locator("#catalog-more").click()
        expect(page.locator(".theorem")).to_have_count(48)
        page.goto(url + "?q=marketable_target_iff#catalog")
        expect(page.locator("#theorem-search")).to_have_value("marketable_target_iff")
        first = page.locator(".theorem").first
        expect(first.locator("strong")).to_have_text("AgriLib.Yield.marketable_target_iff")
        first.locator("summary").click()
        expect(first.locator("pre")).to_contain_text("y < p")
        expect(first.locator('a[href="tasks/#A065"]')).to_be_visible()
        assert page.evaluate("document.documentElement.scrollWidth") <= width + 1
        page.locator("#stock").fill("3")
        expect(page.locator("#shortage")).to_have_text("0")
        expect(page.locator("#verdict")).to_contain_text("physically feasible")
    else:
        expect(page.locator(".seed-task").first).to_be_visible()
        page.locator("#task-search").fill("A048")
        expect(page.locator(".seed-task").first).to_be_visible()
        page.locator(".seed-task details summary").first.click()
        expect(page.locator(".seed-task details[open]")).to_have_count(1)
        page.locator("#task-clear").click()
        expect(page.locator(".seed-task").first).to_be_visible()
    assert not errors, errors
    assert page.evaluate("document.documentElement.scrollWidth") <= width + 1, (path, width, "overflow after controls")

def main():
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "docs").resolve()
    # Run the test that ships with this checkout. Older PR heads predate the tool.
    subprocess.run(["node", str(Path(__file__).resolve().parents[1] / "docs/test_reservoir.js"),
                    str(root / "reservoir.html")], check=True)
    subprocess.run(["node", str(Path(__file__).resolve().parents[1] / "docs/test_yield.js"),
                    str(root / "yield.html")], check=True)
    subprocess.run(["node", str(Path(__file__).resolve().parents[1] / "docs/test_seed.js"),
                    str(root / "seed.html")], check=True)
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(SimpleHTTPRequestHandler, directory=str(root))) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        with sync_playwright() as playwright:
            chrome = shutil.which("google-chrome") or shutil.which("google-chrome-stable")
            browser = playwright.chromium.launch(executable_path=chrome) if chrome else playwright.chromium.launch()
            check_mark_motion(browser, f"http://127.0.0.1:{server.server_port}/")
            for width in (320, 390, 1280):
                context = browser.new_context(viewport={"width":width,"height":850}, is_mobile=width<500, has_touch=width<500, reduced_motion="no-preference")
                for path in PAGES:
                    page = context.new_page()
                    check_page(page, f"http://127.0.0.1:{server.server_port}/", path, width)
                    page.close()
                    print(f"PASS: {path or 'home'} at {width}px")
                context.close()
            browser.close()
        server.shutdown()

if __name__ == "__main__":
    main()
