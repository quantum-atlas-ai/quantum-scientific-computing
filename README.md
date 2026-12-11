# QuantumScientificComputing

量子科学计算研究主线的 Lean 4 形式化：偏微分方程与不确定性量化中的量子算法，包括 Galerkin 目标证书、高对比度椭圆粗空间、干湿交替带上的线性求解、混合与 mortar 有限元的算术证书，以及波动、输运和动理学模型的若干精确有理证书。本仓是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照，只含 Lean 源码、严格消费者与简要形式化笔记，不含问题卡、研究稿或内部评审记录。

- 包名：`QuantumScientificComputing`；测试库：`QuantumScientificComputingTests`。
- 工具链：`leanprover/lean4:v4.35.0`，`autoImplicit = false`。
- 依赖：公开库 [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) 锁定在 `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7`（及其传递依赖 Mathlib、Physlib 等），无私有依赖。
- 许可证：Apache-2.0；来源与导出改动见 [NOTICE](NOTICE)。

## 内容

169 个库模块、41 个严格消费者文件，按 19 个研究单元组织：

| 单元 | 模块 | 内容 |
| --- | ---: | --- |
| `ConservativeThinFilmQuantumMLMC` | 1 | 薄膜桥接缺陷的矩不等式（`BridgeMoments`） |
| `ContactReactionConicCertificates` | 4 | 接触反应锥证书：实际接触行违背上的计数相干搜索、模板上的短稠密见证与最坏情形规模障碍、Coulomb 特征测度公共区域给出的一致容量、单侧接触证书与精确力区间 |
| `CyclicElastoplasticDissipationRearrangement` | 2 | 循环弹塑性耗散的重排：双掩码交换下总滑移的有限向量恒等式，以及局部循环耗散的强耦合不动点估计 |
| `ElasticWaveCrossing` | 2 | 弹性波跨越：Bloch 行列式与光学能量证书、Nyquist 投影界 |
| `EllipticExceedance` | 1 | 椭圆超越族：严格切割阈值与精确计数间隙 |
| `GalerkinQuantumGoalCertificates` | 55 | Galerkin 量子目标证书：目标与方向误差恒等式、拟合网格上的连续弱形式与张量元、插值与 Sobolev 误差尾界、Neumann 级数；原始 XOR 预言机上的材料与载荷字、分层带、SELECT 与观测的相干实现、计数有理中位数，以及标定载荷对读出的量子与随机自适应查询下界 |
| `GoalAfemQuantumSourceDiscovery` | 1 | 目标型 AFEM 量子源发现：RT0 乘积证书的质量守恒障碍 |
| `HighContrastEllipticQuantumCoarseSpace` | 16 | 高对比度椭圆问题的量子粗空间：接地半网格的阻抗与单位流、薄屏容量与对齐孔径流、非对称与对称跨越带的精确响应与校准、查询混合与不相交掩码下界、隐藏弱截面的经典与量子精度查询下界、强分量粗空间与收缩读出 |
| `HighFrequencyAcoustoelasticEnergy` | 1 | 高频声弹能量：交错声学符号与法向透射的有理证书 |
| `HotNeutronCollisionMomentClosure` | 1 | 热中子碰撞矩闭合：折叠谱与公共扇区界的有限有理证书 |
| `LayeredBasinSeismicReceiverScaling` | 1 | 层状盆地地震接收器的标度：代数界面相消、单侧面积偏差与分离的接收器频带 |
| `MixedFEMQuantumInfSup` | 1 | 混合有限元的量子 inf-sup：Biot Schur 存储与悬挂节点的整数算术（局部中点插值与分母清零后的模态存储界代数） |
| `MortarPenaltyRobustQuantumCondensation` | 2 | mortar 罚参数鲁棒的量子凝聚：耦合 mortar 组装的整数能量界与 mortar 迹求逆的算术证书 |
| `NearshoreTsunamiWarningCorrection` | 1 | 近岸海啸预警修正：静水平衡证书与两种网格分辨率下的精确预警质量 |
| `OpenNeutrinoFlavorFluxLogWindow` | 2 | 开放中微子味通量的对数窗口：零扩散三束临界窗口的精确有理系数、三束脉冲恒等式与四次相位和种子系数 |
| `PostShockEntropyFrontQuantumComplexity` | 2 | 激波后熵前沿的量子复杂度：激波熵分子恒等式、一致锥与激波后熵导数 |
| `SchrodingerPoissonCoarseObservableFeedback` | 1 | Schrödinger–Poisson 粗观测反馈：双带密度源与复活示例的有理证书、混合查询步数的可加界 |
| `VlasovFeedbackQuantumPropagation` | 2 | Vlasov 反馈的量子传播：三次 Vlasov 反馈路径的精确有理窗口证书、反馈与掩码轨迹的误差预算 |
| `WetDryQuantumInverseScale` | 73 | 干湿交替带上线性求解的量子逆标度：周期带的三列模板与物理弱解、圆柱谱与 Fourier 模态、分段记录的倍增合并与旋转稳定性、带收费的位算术与平方根、相位与频率生成、取整 Schur 更新与带验证的单标记 Grover 读出，以及空输入对单标记的随机查询下界 |

各单元的模块与形式化范围见 [docs/formalization.md](docs/formalization.md)。`verification/QuantumScientificComputingTests/` 下是严格消费者：它们以独立模块导入库接口，核对公开定理的类型、定义展开与小实例结论。`AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`，遇到其他公理会使构建失败。

## 构建

```bash
lake exe get_cache   # 取公开库与其依赖的预编译产物
lake build           # 构建库与全部严格消费者（含公理审计）
```

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)比较本仓 Qatlib `rev` 与服务 `/healthz` 的实际 revision，只有一致才提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 维护方式

本仓最初是从 QuantumAtlas 开放问题研究仓按主线抽出的公开快照，来源提交与逐处改动记录在 `NOTICE`。原研究仓已移除本仓所含单元的 Lean 源码与严格消费者，它们此后在本仓维护：改动向本仓提 PR，由本仓的 GitHub Actions 判定；问题卡与研究稿留在原研究仓，不进本仓。本仓的模块路径与命名空间已按 `NOTICE` 所述改写，回原仓对照快照时请以来源提交为准。
