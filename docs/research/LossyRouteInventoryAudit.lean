import AgriLibTest.Logistics.LossyRouteInventory

/-! # Lossy-route inventory and liquidity receipt -/

#print axioms AgriLib.Logistics.finalStock
#print axioms AgriLib.Logistics.covers_append
#print axioms AgriLib.Logistics.delivered_bounds
#print axioms AgriLib.Logistics.delivered_compose
#print axioms AgriLib.Logistics.minimumDispatch
#print axioms AgriLib.Logistics.maximumDispatch
#print axioms AgriLib.Logistics.DispatchFeasible
#print axioms AgriLib.Logistics.dispatch_iff
#print axioms AgriLib.Logistics.exists_dispatch_iff
#print axioms AgriLib.Logistics.least_dispatch
#print axioms AgriLib.Logistics.zero_retention_iff
#print axioms AgriLib.Logistics.DatedCashCover
#print axioms AgriLib.Logistics.dated_cash_iff
#print axioms AgriLib.Logistics.funded_dispatch_iff
#print axioms AgriLibTest.LossyRouteInventory.source
#print axioms AgriLibTest.LossyRouteInventory.beforeArrival
#print axioms AgriLibTest.LossyRouteInventory.afterArrival
#print axioms AgriLibTest.LossyRouteInventory.source_rates
#print axioms AgriLibTest.LossyRouteInventory.destination_rates
#print axioms AgriLibTest.LossyRouteInventory.precovered
#print axioms AgriLibTest.LossyRouteInventory.required_load
#print axioms AgriLibTest.LossyRouteInventory.source_room
#print axioms AgriLibTest.LossyRouteInventory.unique_load
#print axioms AgriLibTest.LossyRouteInventory.capacity_failure
#print axioms AgriLibTest.LossyRouteInventory.missed_deadline
#print axioms AgriLibTest.LossyRouteInventory.full_transit_loss
#print axioms AgriLibTest.LossyRouteInventory.funded_boundary
#print axioms AgriLibTest.LossyRouteInventory.retained_stock_illiquidity
#print axioms AgriLib.SeasonsStorage.coversSchedule_iff
#print axioms AgriLib.SeasonsStorage.stockAfterFlow
#print axioms AgriLib.Logistics.routeDelivered
#print axioms AgriLib.FarmFinance.periodCashAfter
