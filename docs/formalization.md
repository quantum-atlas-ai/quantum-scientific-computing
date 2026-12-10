# 形式化笔记：范围与边界

本笔记只写已核验的内容：各单元形式化了什么，以及各模块说明里写明的边界。模块与标题取自导出后的模块说明；定理的完整类型以 Lean 声明为准。来源提交与导出改动见 [NOTICE](../NOTICE)。

## `ConservativeThinFilmQuantumMLMC`（1 个模块）

单元只有 `ConservativeThinFilmQuantumMLMC/BridgeMoments` 一个模块，给出薄膜桥接缺陷的矩不等式。

模块（1）：`BridgeMoments`（Thin-film bridge defect contracts）。

直接导入本单元模块的严格消费者（1 个）：`P03Regression`。

## `ContactReactionConicCertificates`（4 个模块）

接触反应的锥证书单元。各模块的假设以其声明为准。

模块（4）：`CoherentRows`（Counted coherent searches over actual contact row violations）；`DenseWitness`（Short dense witnesses on a template and a worst-case size obstruction）；`KernelCapacity`（Uniform capacity from a common region of the Coulomb feature measure）；`Round3`（One-sided contact certificates and exact force intervals）。

直接导入本单元模块的严格消费者（2 个）：`ContactCompressedCertificateRegression`、`ContactReactionConicCertificatesRound3Regression`。

## `CyclicElastoplasticDissipationRearrangement`（2 个模块）

循环弹塑性耗散的重排单元。

模块（2）：`CyclicSwap`（Finite-vector identity for total slide under a two-mask exchange.）；`Round3`（Strong-coupling fixed-point estimates for local cyclic dissipation.）。

直接导入本单元模块的严格消费者（2 个）：`CyclicElastoplasticDissipationRearrangementRound3`、`CyclicSwapRegression`。

## `ElasticWaveCrossing`（2 个模块）

弹性波跨越单元。

模块（2）：`ElasticBlochRound3`（Bloch determinant and optical energy certificates）；`ElasticMatchedMode`（Nyquist projection bound）。

直接导入本单元模块的严格消费者（2 个）：`ElasticBlochRound3Regression`、`ElasticMatchedModeRegression`。

## `EllipticExceedance`（1 个模块）

单元只有 `EllipticExceedance/EllipticCutRound3` 一个模块。

模块（1）：`EllipticCutRound3`（Strict cut threshold and exact-count gap for an elliptic exceedance family）。

直接导入本单元模块的严格消费者（2 个）：`EllipticCutRound3Regression`、`QcfdStageAxiomAudit`。

## `GalerkinQuantumGoalCertificates`（55 个模块）

拟合网格上的 Galerkin 量子目标证书，共 55 个模块，按名称分为五族；族的说明取自各模块的模块说明。未知输入是原始材料块上字的一个 XOR 预言机。各模块的假设以其声明为准。

- 拟合网格上的连续问题与逼近（26 个模块）：`DiscreteEnergy`、`EnrichedEnergy`、`EnrichedInterpolation`、`EnrichedL2Interpolation`、`FittedContinuousBoundary`、`FittedElements`、`FittedGradientFrame`、`FittedLayerSchedule`、`FittedLayeredCertificate`、`FittedLayeredTape`、`FittedLoadReadout`、`FittedMaterialWord`、`FittedPhysicalLoads`、`FittedPhysicalNeumann`、`FittedPreconditionedLoad`、`FittedProblemInput`、`FittedRealNodes`、`FittedSobolevError`、`FittedTaggedMaterial`、`FittedTargetLevels`、`FittedWeakOperator`、`TensorCellEnergy`、`TransverseJump`、`WeakQuantization`、`WeightedTransverseExtension`、`WeightedTransverseJump`。
- Galerkin 恒等式、Neumann 级数与联合证书（3 个模块）：`GalerkinCertificate`、`JointCertificate`、`NeumannJet`。
- 原始预言机上的查询字与原生线路（15 个模块）：`GalerkinCleanCheckpoint`、`GalerkinControlledReflection`、`GalerkinElementaryTape`、`GalerkinFourier`、`GalerkinIndexedSelect`、`GalerkinLookupSandwich`、`GalerkinMaterialChain`、`GalerkinNativeCopy`、`GalerkinNativeReflection`、`GalerkinNativeThreshold`、`GalerkinRawControlCompiler`、`GalerkinRawJointCounter`、`GalerkinSharedWorkspace`、`GalerkinSynchronizedSelect`、`RawGalerkinOracle`。
- SELECT、观测与联合读出（8 个模块）：`GalerkinJointMaterialLoad`、`GalerkinJointObservation`、`GalerkinNeumannSelect`、`GalerkinObservedSelect`、`GalerkinPhysicalSelect`、`GalerkinRationalMedian`、`PaidJointReadout`、`PaidPairReadout`。
- 查询下界（3 个模块）：`PairQuantumLower`、`PairQueryLower`、`PairRandomizedLower`。


直接导入本单元模块的严格消费者（4 个）：`GalerkinEnrichedEnergyRegression`、`GalerkinFittedReadoutRegression`、`GalerkinMaterialEnrichedRegression`、`GalerkinQuantumGoalCertificatesRegression`。

## `GoalAfemQuantumSourceDiscovery`（1 个模块）

单元只有 `GoalAfemQuantumSourceDiscovery/AfemFloor` 一个模块。

模块（1）：`AfemFloor`（The mass-conservation obstruction for RT0 product certificates A finite sum of cell moment bounds controls the product of the total primal and dual …）。

直接导入本单元模块的严格消费者（2 个）：`GoalAfemQuantumSourceDiscovery/AfemFloorTests`、`QcfdStageAxiomAudit`。

## `HighContrastEllipticQuantumCoarseSpace`（16 个模块）

高对比度椭圆问题的量子粗空间单元。各模块的假设以其声明为准。

模块（16）：`AsymmetricStrip`（Exact port decoder for independently weighted crossing edges Each crossing has its own value. The same decoder assembles the original edge stiffness …）；`HalfGridFlow`（Physical unit flow on the grounded half grid The original row flux is separated into a uniform axial current and a zero-mean correction. They are …）；`HalfGridImpedance`（Grounded half-grid impedance The operator and energy are assembled from the original unit-resistance edges. Grounding the exterior models an …）；`QueryHybrid`（Query hybrids and disjoint-mask lower bounds）；`Round3`（Strong-component coarse spaces and contracted readouts）；`ScreenCapacity`（Screen impedance minimization and open-row reconstruction）；`ScreenSchur`（Thin-screen capacity and aligned aperture flow The half-grid impedances are inputs to the reduction. The aperture flow is the screen trace, with the …）；`StripCalibration`（Calibrated transport in the symmetric crossing strip）；`StripClassicalQueries`（A classical query lower bound for a hidden weak section Random seeds select ordinary adaptive oracle trees. The accounting is over the addresses in …）；`StripCoherentQueries`（Coherent queries for the calibrated strip statistics The raw phase query takes a section address and one selected Boolean field. The evaluated word …）；`StripPrecisionLower`（Quantum precision lower bound for the crossing strip Repeated sections encode a free Boolean word. A sufficiently accurate resistance readout …）；`StripRawDefect`（Raw edge responses for the asymmetric strip The tape below loads the original edge word, acts on a payload while retaining the address and answer, …）；`StripRawPowers`（Deferred-measurement product of strip defect steps All branches keep their first rejection label. A fresh unused label at step `j` receives the …）；`StripReadout`（Weak-patch energies, relative readout, and finite inverse tails）；`SymmetricStrip`（Exact response of the rail-symmetric crossing strip Each interior section has four conductances. The two rail potentials at a column are represented …）；`ThinScreenGrid`（The original two-half thin-screen network The two copies share only the W screen edges. The left and right horizontal edges are oriented with the …）。

直接导入本单元模块的严格消费者（4 个）：`HighContrastEllipticQuantumCoarseSpaceRegression`、`HighContrastEllipticQuantumCoarseSpaceRound3Regression`、`HighContrastRawQueriesRegression`、`HighContrastScreenSchurRegression`。

## `HighFrequencyAcoustoelasticEnergy`（1 个模块）

单元只有 `HighFrequencyAcoustoelasticEnergy/Acoustoelastic` 一个模块。

模块（1）：`Acoustoelastic`（Rational certificates for the staggered acoustic symbol and normal transmission.）。

直接导入本单元模块的严格消费者（1 个）：`AcoustoelasticRegression`。

## `HotNeutronCollisionMomentClosure`（1 个模块）

单元只有 `HotNeutronCollisionMomentClosure/HotNeutron` 一个模块。

模块（1）：`HotNeutron`（Finite rational certificates for folded spectra and shared sector bounds.）。

直接导入本单元模块的严格消费者（1 个）：`HotNeutronCollisionMomentClosure`。

## `LayeredBasinSeismicReceiverScaling`（1 个模块）

单元只有 `LayeredBasinSeismicReceiverScaling/Seismic` 一个模块。

模块（1）：`Seismic`（Algebraic interface cancellation, one-sided area bias, and separated receiver bands.）。

直接导入本单元模块的严格消费者（1 个）：`SeismicRegression`。

## `MixedFEMQuantumInfSup`（1 个模块）

单元只有 `MixedFEMQuantumInfSup/BiotSchur` 一个模块；约化存储不等式以求和的倒数界为假设。

模块（1）：`BiotSchur`（Integer arithmetic for Biot Schur storage and hanging nodes These lemmas verify local midpoint interpolation and the denominator-cleared algebra of …）。

直接导入本单元模块的严格消费者（1 个）：`MixedFEMBiotSchurRegression`。

## `MortarPenaltyRobustQuantumCondensation`（2 个模块）

mortar 罚参数鲁棒的量子凝聚单元。

模块（2）：`MortarCoupledAssembly`（Integer energy bounds for coupled mortar assembly）；`MortarTraceInverseRound3`（Round 3 arithmetic certificates for the 1995 research draft.）。

直接导入本单元模块的严格消费者（3 个）：`MortarCoupledAssemblyRegression`、`MortarTraceInverseRound3Regression`、`QcfdStageAxiomAudit`。

## `NearshoreTsunamiWarningCorrection`（1 个模块）

单元只有 `NearshoreTsunamiWarningCorrection/Tsunami` 一个模块。

模块（1）：`Tsunami`（Hydrostatic at-rest certificates and exact warning masses for two grid resolutions.）。

直接导入本单元模块的严格消费者（1 个）：`TsunamiRegression`。

## `OpenNeutrinoFlavorFluxLogWindow`（2 个模块）

开放中微子味通量的对数窗口单元。

模块（2）：`NeutrinoFlavor`（Exact rational coefficients for the zero-diffusion three-beam critical window.）；`Round3`（Three-beam pulse identities and quartic phase and seed coefficients.）。

直接导入本单元模块的严格消费者（2 个）：`OpenNeutrinoFlavorFluxLogWindow`、`OpenNeutrinoFlavorFluxLogWindowRound3`。

## `PostShockEntropyFrontQuantumComplexity`（2 个模块）

激波后熵前沿的量子复杂度单元。

模块（2）：`EntropyFront`（Shock entropy numerator identity）；`Round3`（Agreement cone and post-shock entropy derivative）。

直接导入本单元模块的严格消费者（2 个）：`EntropyFrontRegression`、`PostShockEntropyFrontQuantumComplexityRound3Regression`。

## `SchrodingerPoissonCoarseObservableFeedback`（1 个模块）

单元只有 `SchrodingerPoissonCoarseObservableFeedback/SchrodingerPoisson` 一个模块。

模块（1）：`SchrodingerPoisson`（Rational certificates for the two-band density source and the revival example, and an additive bound for hybrid query steps.）。

直接导入本单元模块的严格消费者（1 个）：`SchrodingerPoissonRegression`。

## `VlasovFeedbackQuantumPropagation`（2 个模块）

Vlasov 反馈的量子传播单元。

模块（2）：`PathWindow`（Exact rational window certificate for a cubic Vlasov feedback path）；`Round3`（Error budgets for Vlasov feedback and masked trajectories）。

直接导入本单元模块的严格消费者（2 个）：`P16Regression`、`QcfdStageAxiomAudit`。

## `WetDryQuantumInverseScale`（73 个模块）

干湿交替周期带上线性求解的量子逆标度，共 73 个模块，按名称分为七族；族的说明取自各模块的模块说明。周期带的内部第一、四象限为湿区，中间两个为干区。各模块的假设以其声明为准。

- 周期带与圆柱谱（15 个模块）：`CubicBarrier`、`CylinderComparison`、`CylinderContact`、`CylinderDual`、`CylinderFourier`、`CylinderTrace`、`GridCircuit`、`GridEndToEnd`、`GridGreen`、`GridGrover`、`GridOracle`、`GridPhysical`、`ModalCoercivity`、`PhysicalStencil`、`PublishedStripGeometry`。
- Fourier 模态与模态记录（11 个模块）：`FrequencyBlocks`、`GeneratedFrequencySum`、`ModalBinComparison`、`ModalBitReadout`、`ModalFinalStability`、`ModalIntervalRecord`、`ModalRankReadout`、`ModalWrapAlignment`、`PhysicalModalLoads`、`PhysicalModalRecord`、`PublicGridCoefficients`。
- 分段 Schur 消去与稳定性（16 个模块）：`BoundedSchurWord`、`CheckedSchurStability`、`CubicReadout`、`SchurBlocks`、`SchurEnvelope`、`SchurReplay`、`SchurTrace`、`SegmentAddressRecord`、`SegmentBasisRotation`、`SegmentErrorBudget`、`SegmentGenerator`、`SegmentInitialization`、`SegmentMergeStability`、`SegmentRecursionStability`、`SegmentRotationStability`、`SegmentTraceAlignment`。
- 带收费的位算术与旋转（13 个模块）：`BitArithmetic`、`BitReadout`、`DyadicHalfAngle`、`FixedSeedBounds`、`MeteredBitRuntime`、`MeteredSquareRoot`、`PublicFixedPoint`、`PublicRotor`、`PublicRotorError`、`PublicRotorReplay`、`SignedBitArithmetic`、`SizedBitRuntime`、`SizedSignedRuntime`。
- 生成的程序与读出（13 个模块）：`ExecutedReadout`、`GaugedModalReadout`、`GeneratedModalReadout`、`GeneratedModalReplay`、`GeneratedPaidReadout`、`GeneratedPhaseAccuracy`、`GeneratedPhaseTotal`、`GeneratedPhysicalWindow`、`PublicSegmentSchedule`、`PublicSegmentSeed`、`PublicStripGenerator`、`RoundedSearch`、`SharpSearch`。
- 记录格式与包络（1 个模块）：`AugmentedTraceEnvelope`。
- 其他（4 个模块）：`CyclicStencilCut`、`FiniteResponse`、`PaidModalReadout`、`Round3`。


直接导入本单元模块的严格消费者（10 个）：`WetDryQuantumInverseScaleCubicBarrierRegression`、`WetDryQuantumInverseScaleEndToEndRegression`、`WetDryQuantumInverseScaleExecutedRegression`、`WetDryQuantumInverseScaleGeneratedReadoutRegression`、`WetDryQuantumInverseScaleGridRegression`、`WetDryQuantumInverseScaleNumericalReadoutRegression`、`WetDryQuantumInverseScalePublicGeneratorRegression`、`WetDryQuantumInverseScaleRegression`、`WetDryQuantumInverseScaleRound3Regression`、`WetDryQuantumInverseScaleRoundedSearchRegression`。

## 严格消费者与公理

共有 41 个严格消费者文件，位于 `verification/QuantumScientificComputingTests/`：`AcoustoelasticRegression`、`ContactCompressedCertificateRegression`、`ContactReactionConicCertificatesRound3Regression`、`CyclicElastoplasticDissipationRearrangementRound3`、`CyclicSwapRegression`、`ElasticBlochRound3Regression`、`ElasticMatchedModeRegression`、`EllipticCutRound3Regression`、`EntropyFrontRegression`、`GalerkinEnrichedEnergyRegression`、`GalerkinFittedReadoutRegression`、`GalerkinMaterialEnrichedRegression`、`GalerkinQuantumGoalCertificatesRegression`、`GoalAfemQuantumSourceDiscovery/AfemFloorTests`、`HighContrastEllipticQuantumCoarseSpaceRegression`、`HighContrastEllipticQuantumCoarseSpaceRound3Regression`、`HighContrastRawQueriesRegression`、`HighContrastScreenSchurRegression`、`HotNeutronCollisionMomentClosure`、`MixedFEMBiotSchurRegression`、`MortarCoupledAssemblyRegression`、`MortarTraceInverseRound3Regression`、`OpenNeutrinoFlavorFluxLogWindow`、`OpenNeutrinoFlavorFluxLogWindowRound3`、`P03Regression`、`P16Regression`、`PostShockEntropyFrontQuantumComplexityRound3Regression`、`QcfdStageAxiomAudit`、`SchrodingerPoissonRegression`、`SeismicRegression`、`TsunamiRegression`、`WetDryQuantumInverseScaleCubicBarrierRegression`、`WetDryQuantumInverseScaleEndToEndRegression`、`WetDryQuantumInverseScaleExecutedRegression`、`WetDryQuantumInverseScaleGeneratedReadoutRegression`、`WetDryQuantumInverseScaleGridRegression`、`WetDryQuantumInverseScaleNumericalReadoutRegression`、`WetDryQuantumInverseScalePublicGeneratorRegression`、`WetDryQuantumInverseScaleRegression`、`WetDryQuantumInverseScaleRound3Regression`、`WetDryQuantumInverseScaleRoundedSearchRegression`。

`verification/QuantumScientificComputingTests/AxiomAudit.lean` 在编译期审计库中全部定理的公理闭包，只允许 `propext`、`Classical.choice`、`Quot.sound`；该文件与构建骨架一起加入，不是研究仓的内容。
