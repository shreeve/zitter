# 16 · Electrical discharge

[All 27 studies](../README.md) · Experiment · Use measured interface power as the reference plane for the lithium discharge in [#27](../27-lithium-discharge/README.md).

**Interface benchmark.** A 702 W hemisphere gives 62 W at the interface by ray tracing. A separate tool reported 30 W.

[Ushio, Figure 7](https://www.ushio.co.jp/jp/technology/lightedge/200803/100357.html) distinguishes the burst discharge from its 3.3 mm² sr collector calculation. We use 62/702 as a modeled transfer, without another transport factor. [XTREME's 30 W report](https://www.ushio.co.jp/en/news/1002/2011-2011/101316.html) is independent evidence of interface power on a different design. Neither is a 500 W demonstration.

A 702 W source would need 71.2% delivery at continuous duty. At the published modeled collection, 5.66 kW in the hemisphere would be needed. A source four times brighter coupled to twice the collection still gives only 496 W at full duty. Scaling both independently is generous because the source image can grow. Hold pending sustained measurements at matched étendue and collector lifetime. This avoids the specific droplet chain while retaining tin and a hot plasma.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
