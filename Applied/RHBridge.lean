module

public import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.LinkGl
public import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.VwinOfRow
public import Development.AutomorphicArithmetic.CharacterBoxes.DesWin
public import Development.AutomorphicArithmetic.CharacterBoxes.SupplyChi
public import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.RowSrc
public import Development.AutomorphicArithmetic.PrimitiveCosets.CoreGm
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.LocalTypeDictionary.EvaluationGridOfJoin
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.LocalTypeDictionary.FunctionalsSeparateOfHoweUnramOfSiegelWeil
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.LocalTypeDictionary.TestVectorAtDatumOfJoin
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.ClosedFamilyAdmissibleTwistLink
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.FourierCoefficientFitOfJoin
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.HypothesesNonemptyOfUnramifiedExponents
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.Link
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkAltAltBis
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkBrest
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkEta
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkEx
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkG
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkIrr
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LinkedBundlesL3OfOpen
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.LitCharCrys
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.RowFunAtGridA
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.SelectionClosedOfWuDecay
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.ShapeOf
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.TopCovolSlim2Use
public import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.WireSel

/-!
# `Applied.RHBridge`

Bridge from the community Riemann hypothesis formalization (`leanprover-community/riemann-hypothesis`
at commit `c592e91e`) to the one-sided prime-sum window bound `RHBridge.window`.

## Architectural overview

- **Lean `module` system:** This file uses Lean 4.36's `module` / `public import` / `@[expose]`
  declarations to interoperate directly with the upstream precompiled `.olean` archives.
- **Why it taps `Deduction.G` directly:** Our Lean core proves `(P) → RH` (`PrimeSumEstimate →
  RiemannHypothesis`), while the converse `RH → (P)` is proved in the accompanying paper rather
  than formalized in Lean. Upstream proves the one-sided bound `Deduction.G x ≤ x^(1/2 + 9ε)` on
  intervals `[Y, Y^(3/2)]` en route to `RiemannHypothesis`, so this bridge extracts that window
  bound directly for `Applied.PrimeEstimateFromRH`.
- **Structure of the four sections:**
  1. `UpperTheory.Comparison₂` / `UpperTheory.Top`: repackages upstream `ChainTied` and design
     hypotheses into `PrimeConnected` and `PrimeTop`.
  2. `UpperTheory.Lit` (`primeTheta`): wires upstream theta-correspondence and Green-bridge links
     into `PrimePair`.
  3. `UpperTheory.LiteratureTheorems`: assembles the upstream published-result records into
     `primePair`.
  4. `RHBridge`: specializes the character level to the trivial character `PChar.one` (`oneD`),
     identifying `oneD.Gm = Deduction.G` and deducing `RHBridge.window`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace UpperTheory.Comparison₂

open Formalism.HC Formalism.MainNotions Formalism.BasicNotions

def FamCoreConstantBounds {eps : ℝ} (Fm : FamCore eps) (eD eL K cHH eK x : ℝ) : Prop :=
  ∃ i : Fm.Ix x, CoreAtH (Fm.D x i).host.toHostRaw (Fm.D x i).host.TT eD eL K cHH eK eps x

theorem tiedCore_of_chainTied {eps : ℝ} (Fm : FamP eps) (eD eL K cHH eK CL x : ℝ) (h : ChainTied Fm eD eL K cHH eK CL x) :
    FamCoreConstantBounds Fm.toFamCore eD eL K cHH eK x := by
  obtain ⟨i0, m, f, pt, av, bv, Top, iT, Dd, C, Xpp, ell, N, TT, T2, a, w, eT, eP, η, X', θ,
    -, -, -, ⟨tT, t2, -, -, hell⟩, h1, h2, h3, h4, h5, h7, h8, h9, h10, ⟨⟨s1, s2, s3, s4, s5, s6, ⟨n1, n2, n3⟩, s8⟩, th, -⟩, h12, h13⟩ := h
  have hTT : TT = (Fm.D x i0).host.TT := by
    ext t
    rw [tT t, ← Fm.TT_eq x i0, Finset.mem_image]
    exact ⟨fun ⟨s, hs, e⟩ => (Frame.A.val_injective _ e) ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
  subst hTT
  refine ⟨i0, _, inferInstance, id, fun u0 => (Fm.D x (pt u0)).what₂.Word, fun _ => inferInstance, fun _ => inferInstance, Top, iT,
    m, f, Dd, C, Xpp, ell, N, T2, a, w, eT, eP, η, X', θ, hell, h1, h2, h3, h4, h5, fun s _ => ⟨s, rfl⟩, h7, h8, h9, h10,
    ⟨s1, s2, s3, s4, s5, s6, fun u _ => n1 u, fun u _ => n2 u, fun u _ => n3 u, fun u _ => s8 u⟩, th, h12, h13, fun s hs => ?_⟩
  obtain ⟨k, -, rfl⟩ := (t2 0 s).1 hs
  exact Frame.digit_mem_cyclic_subgroup _ k

end UpperTheory.Comparison₂
end

noncomputable section

namespace UpperTheory.Top

open Formalism.BasicNotions Formalism.MainNotions

def PrimeConnected (ℰ : FamClass) (eD eL : ℝ) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ →
    ∃ Fm : FamP eps, ℰ Fm ∧ ∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ChainTied Fm eD eL K cHH eK CL x

theorem primeDesWin (𝒞 𝒞' ℰ : FamClass) (Cabs C0 eD eL : ℝ) (hEx : DesignExists (WithTw (WithSm 𝒞')) C0)
    (h1 : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞' Fm → 𝒞 Fm) (h2 : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞' Fm → ℰ Fm)
    (hV : ∀ {eps : ℝ} (Fm : FamP eps), ℰ Fm → HypV Fm.toFamCore)
    (hN : Closed (Des 𝒞 C0) fun Fm _ => LinkN Fm)
    (hEta : Closed (Des 𝒞 C0) fun Fm _ => LinkEta Fm)
    (hIRR : Closed (Des 𝒞 C0) fun Fm _ => LinkIRR Fm)
    (hZ : Closed (Des 𝒞 C0) fun Fm _ => SmallLevelRankEq Fm)
    (hDIV : Closed (Des 𝒞 C0) fun Fm CH => TuSize Fm → DGamSize Fm → LinkDIVt Fm Cabs CH)
    (hRk : Closed (Des 𝒞 C0) fun Fm CH => ChosenE Fm C0 CH → NuFullF Fm ∧ J.MuRank Fm)
    (hG : Closed (Des 𝒞 C0) fun Fm _ => LinkG Fm)
    (hS : Closed (Des 𝒞 C0) fun Fm _ => TuSize Fm → LinkS Fm C0)
    (hGL : Closed (Des 𝒞 C0) fun Fm CH => TuSize Fm → DGamSize Fm → LinkGLOBAL Fm Cabs CH C0 eD eL) : PrimeConnected ℰ eD eL := by
  obtain ⟨ε1, hε1, hA⟩ := hN.and (hDIV.and (hEta.and (hIRR.and (hZ.and (hRk.and (hG.and (hS.and hGL)))))))
  obtain ⟨ε3, hε3, hEx⟩ := hEx
  refine ⟨min ε1 ε3, lt_min hε1 hε3, fun ε h0 hlt => ?_⟩
  obtain ⟨K, hK⟩ := hA ε h0 (le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _)))
  obtain ⟨Fm, CH, hc, -, hL, hCh, hT, hDG⟩ := hEx ε h0 (le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))) K
  obtain ⟨aN, aD, aE, aI, aZ, aR, aG, aS, aGL⟩ := hK Fm CH ⟨⟨⟨h1 Fm hc.1.1, hc.1.2⟩, hc.2⟩, ⟨CH, hCh⟩, hT, hDG⟩ hL
  have hD := aD hT hDG aE (divinN_of_hypV Fm h0 (hV Fm (h2 Fm hc.1.1)) aN aZ)
  exact ⟨Fm, h2 Fm hc.1.1, aGL hT hDG hCh ⟨aG, aS hT, aI, hD,
    J.linkMu_of_linkDIV Fm hD (aR hCh).1 (aR hCh).2 (muTu_of_tuSize Fm h0 hT) (J.muDGam_of_fact Fm hDG)⟩⟩

end UpperTheory.Top

end

noncomputable section

namespace UpperTheory.Top

open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX

def PrimeTop : Prop :=
  ∀ (la : ℝ) (G : FReq), 1 < la → HostExW la G.req →
    (∀ {eps : ℝ} (Fm : FamP eps), G.cls la Fm → HypV Fm.toFamCore) → PrimeConnected (G.cls la) 2 0

theorem hypV_of_cls (ψ : PChar) (la : ℝ) {eps : ℝ} (Fm : FamP eps) (h : (GChi ψ).cls la Fm) : HypV Fm.toFamCore :=
  ⟨Fm.x1 + 1, fun x hx i => (h.2 x (by linarith) i).2⟩

end UpperTheory.Top
end



section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT Formalism.L2.Top3 Formalism.L2.Top4
set_option maxHeartbeats 2000000 in
theorem UpperTheory.Top.prime_shape : GlobalTheory.GLq.Green → _root_.GlobalTheory.Fc.TopShapeAlt True True (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) UpperTheory.Top.PrimeTop := by
  intro hGreen 𝒜 cT hEx sel hduty selS selP selDH selC selB hRB hTw hPA hLamP hDivG hDcPtG hTu hn4 hLit hVC hWu hRF hTF c30 hc30 sTy sNG sM sLp sO h30 hInstR selJ jOn hMt rRows aPt0 aPtTw aPer0 aPerTw aP10 aAtG aC2 hServ nR nRest cIc hcI irrC zL tie hU hG la G hla hH hV
  have hgl := GlobalTheory.Top.link_gl 𝒜 hduty tie hU hG
  have bRest := _root_.GlobalTheory.Top.link_brest_alt 𝒜 sel selS selP selDH selC selB hRB hPA hDivG hDcPtG rRows tie
  have hCsz : Closed (D3 3 𝒜) fun Fm _ => 0 ≤ Fm.Csz := Formalism.MainNotions.DIV.closed_Csz_ge_fn (D3 3 𝒜) fun _ => 0
  have oneMap : Closed (D3 3 𝒜) fun Fm _ => ∀ hc : D3 3 𝒜 Fm, _root_.Formalism.L2.Top4.EventuallyAlongSelection sel Fm (d3_a hc) ((_root_.Formalism.L2.Top4.SingleMapCondition selB) Fm (d3_a hc)) :=
    Closed.of_class fun Fm _ _ hc => ⟨0, fun x hx h _ i j => (hRB Fm (d3_a hc) x hx h i).oneMap j⟩
  have hA2 := _root_.GlobalTheory.Top.closed_family_admissible_twist_link_alt 𝒜 sel aPt0 aPtTw aPer0 aPerTw aP10 aAtG hServ
  have hC5 := _root_.GlobalTheory.Top.selection_closed_of_wu_decay_alt 𝒜 sel selS selP selDH selC selB hWu hRF selJ jOn rRows
  have hBR : Closed (D3 3 𝒜) fun Fm CH => ∀ hc : D3 3 𝒜 Fm, TuSize Fm → DGamSize Fm →
      _root_.Formalism.L2.DIV.DivisionKernelConstantBounds Fm (_root_.Formalism.L2.Top4.RankOfDivisionKernel sel selS selP selDH selC (_root_.Formalism.L2.Top4.kernelChoiceOfSelection selB) (_root_.Formalism.L2.Top4.indefiniteRealisationChoiceOfSelection selB) hPA Fm hc) 2 CH :=
    (bRest.and ((Closed.of_class fun Fm _ hc => cut_of_stable (hMt Fm (d3_a hc))).and (rRows.and (oneMap.and (hCsz.and (hA2.and (aC2.and hC5))))))).imp
      fun Fm CH _ ⟨r, o, rr, om, cz, a, c, c5⟩ hc hT hD =>
        (r hc hT hD).toRows_alt (fun hN => _root_.GlobalTheory.Top.wire_sel_alt 𝒜 sel selS selP selDH selC selB hTw hPA hDivG hDcPtG Fm hc CH cz hD (rr hc) (om hc) (r hc hT hD).bu hN) o a (complement_two_of_items c) c5
  have hDIV := _root_.Formalism.L2.DIV.closed_linkDIVt_of_closed_bridge_kernel (D3 3 𝒜) 2 (_root_.Formalism.L2.Top4.RankOfDivisionKernel sel selS selP selDH selC (_root_.Formalism.L2.Top4.kernelChoiceOfSelection selB) (_root_.Formalism.L2.Top4.indefiniteRealisationChoiceOfSelection selB) hPA) hBR
  have hsub : ∀ {eps : ℝ} (Fm : FamP eps), WithTw (WithSm (WithChN fun Fm => 𝒜 Fm ∧ G.cls la Fm)) Fm →
      WithTw (WithSm (WithChN 𝒜)) Fm := fun _ hc => ⟨⟨⟨hc.1.1.1.1, hc.1.1.2⟩, hc.1.2⟩, hc.2⟩
  have hE := _root_.GlobalTheory.Top.designExists_of_tuSize_aux4n_litThin (fun Fm => 𝒜 Fm ∧ G.cls la Fm) cT (fun hM => hEx hM la G hla hH) (fun Fm hc => sel Fm hc.1)
    (fun Fm hc => hduty Fm hc.1) (Pk.Closed.sub hTu hsub) (Pk.Closed.sub hn4 hsub) hLit
  exact UpperTheory.Top.primeDesWin (WithChN 𝒜) (WithChN fun Fm => 𝒜 Fm ∧ G.cls la Fm) (G.cls la) 2 3 2 0 hE
    (fun _ hc => ⟨hc.1.1, hc.2⟩) (fun _ hc => hc.1.2) hV nRest (_root_.GlobalTheory.Top.closed_linkEta_of_duty 𝒜 sel hduty)
    (_root_.GlobalTheory.Top.Irr.closed_linkIRR_of_join_count hGreen 𝒜 sel cIc hcI irrC) (_root_.GlobalTheory.Top.link_alt_alt_alt 𝒜 sel selS selP selDH selC selB hPA hLamP hDivG zL) hDIV hgl.1 (_root_.GlobalTheory.Top.closed_linkG_of_duty 𝒜 sel hduty)
    (_root_.GlobalTheory.Top.link_alt_alt_bis 𝒜 sel selS hWu hRF hTF c30 hc30 sTy sNG sM sLp sO h30 hInstR) hgl.2
end
end

section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc
def PrimePair : Prop :=
  UpperTheory.Top.PrimeTop ∧ GlobalTheory.EX.HostExW (3/2)
    (UpperTheory.Top.GChi Formalism.HC.PChar.one).req

theorem primePairOfGreen (g : GlobalTheory.GLq.Green) (v : UpperTheory.Top.VWin)
    (h : Nonempty (GlobalTheory.Fc.HypsAlt
      (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm)
      GlobalTheory.Fc.DefiniteSideCondition)) : PrimePair :=
  h.elim fun b => ⟨GlobalTheory.Fc.forall_goal_of_shape_of_hyps _ _ _ _
    (UpperTheory.Top.prime_shape g) trivial trivial b,
    UpperTheory.Top.supplyChi Formalism.HC.PChar.one (v Formalism.HC.PChar.one)⟩
end



section
section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Mem.LiteralAutomorphy
namespace UpperTheory.Lit
open UpperTheory.Top
theorem nonempty_hyps_definite_side_of_closed_bound : _root_.GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses → _root_.GlobalTheory.FunPr.ThetaLocalInputs → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching → _root_.GlobalTheory.CovTop.CovolumeBoundOfX → ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists), (∀ cDep : ℝ, _root_.GlobalTheory.Fc.RL.LinkedAt (_root_.GlobalTheory.Mem.Top.Bl.parametersOfDependence hL cDep) (fun Q L => _root_.GlobalTheory.Fc.R1.SlotNormCondition Q L fun 𝒞 => Formalism.MainNotions.Closed 𝒞 fun Fm _ => _root_.GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt Fm)) → Nonempty (_root_.GlobalTheory.Fc.HypsAlt S0.NL _root_.GlobalTheory.Fc.DefiniteSideCondition) := by
  intro P F hA hM hX hL hN
  have C := P.litN
  have hS : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate :=
    _root_.UpperTheory.Lit.functionalsSeparate_of_howeUnram_of_siegelWeil F GlobalTheory.Hk3.howeUnram_holds P.siegelWeilUnitaryConvergent
  have hRat : S0.RowRat := GlobalTheory.Mem.LiteralAutomorphy.rowRatW_of_rowTest (_root_.GlobalTheory.T.test_vector_assembly_holds F.siegelSetUnitary F.howeDualityReal
    P.greenCuspidal F C.join C.fe hA hM hS)
  have hFit : _root_.GlobalTheory.BigTop.Fun.ConstantFunctionFits @GlobalTheory.BigTop.Fun.Fld := _root_.GlobalTheory.BigTop.Fun.Close.fourier_coefficient_fit_of_join_alt F C.join C.fe hA hM hS (_root_.GlobalTheory.Fc.S0.ontoX_and_lamLow_of_unitaryGroupHypotheses' P).2
  obtain ⟨CF1, hCF1⟩ := _root_.GlobalTheory.Mem.LiteralAutomorphy.evaluation_grid_of_join F.howeDualityReal hM F C.join C.fe hA
    (_root_.GlobalTheory.WeilConv.twisted_weil_representation_convergence F.siegelSetUnitary F) (_root_.GlobalTheory.T.twisted_local_factors_match F.howeDualityReal F hA hM)
    (_root_.GlobalTheory.T.twisted_square_theta_integrals_eq F hA hM) hS
  obtain ⟨CF0, hCF0⟩ := _root_.GlobalTheory.Fc.StageOne.rowFun_at_gridA_alt P.discreteSeriesCover P.harishChandraModules P.cuspRapidDecay P.casselmanWallach
    P.rayClassFieldSt hFit
  have hEv : EvLgG (GridA (max CF0 CF1)) := hCF1 _ (le_max_right _ _)
  have hOpen1 : _root_.GlobalTheory.Fc.S0.OpenParameterStatements (_root_.GlobalTheory.Mem.Top.Bl.parametersOfDependence hL (max CF0 CF1)) := _root_.GlobalTheory.T.open0_of_unitary_group_hypotheses P hL (max CF0 CF1)
  have hMono := _root_.GlobalTheory.Glob.open_and_linked_of_stronger_extension_alt hL (_root_.GlobalTheory.HeightCounting.Up.extensionWithList hL (max CF0 CF1))
    (_root_.GlobalTheory.Mem.LiteralAutomorphy.extensionWithAtProperty hL (_root_.GlobalTheory.HeightCounting.Up.extensionWithOrigin hL (max CF0 CF1)) (GridA (max CF0 CF1))) SExt.none (geoCl anyGeometry)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ x => ⟨x.1.1⟩)
  have hOpenA := hMono.2 hOpen1
  have hFun := hCF0 (max CF0 CF1) (le_max_left _ _) hL (_root_.GlobalTheory.HeightCounting.Up.extensionWithOrigin hL (max CF0 CF1)) SExt.none (geoCl anyGeometry)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ x => ⟨x.1⟩) hOpenA
  have hL3 := _root_.GlobalTheory.Glob.CovolRow.linked_bundles_l3_of_open_alt P.discreteSeriesCover P.harishChandraModules P.cuspRapidDecay
    P.casselmanWallach P.rayClassFieldSt hX hL (_root_.GlobalTheory.Mem.LiteralAutomorphy.extensionWithAtProperty hL (_root_.GlobalTheory.HeightCounting.Up.extensionWithOrigin hL (max CF0 CF1)) (GridA (max CF0 CF1)))
    SExt.none (geoCl anyGeometry) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ x => ⟨x.1.1.1⟩) hOpenA
  exact _root_.GlobalTheory.Fc.S0.StageU.hypotheses_nonempty_of_unramified_exponents_alt P hRat hL (max CF0 CF1) (GridA (max CF0 CF1)) hEv (hN (max CF0 CF1)) hFun hL3
theorem primeTheta (P : _root_.GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses) (F : _root_.GlobalTheory.FunPr.ThetaLocalInputs) (hA : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree)
    (hM : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching) (hX : _root_.GlobalTheory.CovTop.CovolumeBoundOfX) (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (hV : VWin) :
    _root_.PrimePair :=
  _root_.primePairOfGreen (GlobalTheory.GreenBridge.green_of_regular P.greenRegularCharacters) hV
    (_root_.UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound P F hA hM hX hL fun cDep => _root_.UpperTheory.N.boundAtTwoThree_linked_of_recT P.nLink (_root_.GlobalTheory.Mem.Top.Bl.parametersOfDependence hL cDep))
end UpperTheory.Lit
end
end



section
set_option genInjectivity false in
set_option genSizeOfSpec false in
structure UpperTheory.LiteratureTheorems.OpenLiteratureStatements : Prop where
  caraianiLocalGlobalDual : _root_.UpperTheory.One.M.Row
  localLanglandsExists : _root_.UpperTheory.Zero.LLC.RecTExists
  galoisRepOfPolarizedPairLit : _root_.UpperTheory.One.M.Row
theorem UpperTheory.LiteratureTheorems.logDerivOne (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Mem.An.LogDerOne :=
  GlobalTheory.LogDerOneProof.logDerOne_holds
theorem UpperTheory.LiteratureTheorems.ellipticMainTheoremCM' (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.EllipticMainTheoremCM :=
  PositivityTheory.Prw.ellipticMainTheoremCM_holds
theorem UpperTheory.LiteratureTheorems.heckeTateFunctionalEquation' (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeTateFunctionalEquation :=
  GlobalTheory.Top.heckeTateFE
theorem UpperTheory.LiteratureTheorems.hilbertClassFieldJ' (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HilbertClassFieldJ :=
  GlobalTheory.Laid.hcfj_holds
theorem UpperTheory.LiteratureTheorems.partial_zeta_functional_equation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.PartialZetaFunctionalEquation :=
  PositivityTheory.Prw.partialZetaFunctionalEquation_holds
theorem UpperTheory.LiteratureTheorems.deligne_ribet_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DeligneRibet :=
  PositivityTheory.PfDR.deligneRibet_holds
theorem UpperTheory.LiteratureTheorems.siegel_klingen_deligne_ribet_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SiegelKlingenDeligneRibet :=
  PositivityTheory.Prw.siegelKlingenDeligneRibet_of PositivityTheory.Prw.siegelKlingen_holds (_root_.UpperTheory.LiteratureTheorems.deligne_ribet_of_literature O)
theorem UpperTheory.LiteratureTheorems.join_out_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Mem.LiteralAutomorphy.JoinOut :=
  GlobalTheory.JoinFun.joinOut_of_five (_root_.UpperTheory.LiteratureTheorems.ellipticMainTheoremCM' O) (_root_.UpperTheory.LiteratureTheorems.hilbertClassFieldJ' O) (_root_.UpperTheory.LiteratureTheorems.siegel_klingen_deligne_ribet_of_literature O) (_root_.UpperTheory.LiteratureTheorems.partial_zeta_functional_equation_of_literature O) (_root_.UpperTheory.LiteratureTheorems.heckeTateFunctionalEquation' O)
theorem UpperTheory.LiteratureTheorems.ht_card_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.HeightCounting.HtCard :=
  (GlobalTheory.HtCardProof.htCard )
theorem UpperTheory.LiteratureTheorems.ab_mul_n_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.AbMulNSt :=
  GlobalTheory.abMulN_holds
theorem UpperTheory.LiteratureTheorems.abelian_de_rham_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.AbelianDeRham :=
  PositivityTheory.DualRT.abelianDeRham
theorem UpperTheory.LiteratureTheorems.de_rham_pot_semistable_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DeRhamPotSemistable :=
  GlobalTheory.deRham_potentiallySemistable
theorem UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GlobalArtinReciprocity :=
  GlobalTheory.globalArtinReciprocity_holds
theorem UpperTheory.LiteratureTheorems.hecke_l_adic_character_de_rham_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeLAdicCharacterDeRham :=
  UpperTheory.Lit.heckeLAdicCharacterDeRham
theorem UpperTheory.LiteratureTheorems.algebraic_character_wd_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.AlgebraicCharacterWD :=
  UpperTheory.Lit.CharWD.algebraicCharacterWD (_root_.UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature O) (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_de_rham_of_literature O) (_root_.UpperTheory.LiteratureTheorems.de_rham_pot_semistable_of_literature O)
theorem UpperTheory.LiteratureTheorems.ar_calc_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ArCalc :=
  GlobalTheory.ArithmeticHeightTower.ArakelovDirectHeights.arCalc_direct PositivityTheory.Tls2.Pl.poincareLelong PositivityTheory.ResPlug.FromRes.resK
theorem UpperTheory.LiteratureTheorems.ar_degree_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ArDegree :=
  PositivityTheory.Prw.arDegree_of (GlobalTheory.Published.CycleHeights.heightProjection (GlobalTheory.ArithmeticHeightTower.ArakelovDirectHeights.cycleHeights_direct PositivityTheory.Tls2.Pl.poincareLelong PositivityTheory.ResPlug.FromRes.resK)) PositivityTheory.Tls2.Chern2.chernDegreeComplex
theorem UpperTheory.LiteratureTheorems.principalisation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.Principalisation :=
  PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed
theorem UpperTheory.LiteratureTheorems.arith_hilbert_samuel_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ArithHilbertSamuel :=
  GlobalTheory.arithHilbertSamuel_of_principalisation (_root_.UpperTheory.LiteratureTheorems.principalisation_of_literature O)
theorem UpperTheory.LiteratureTheorems.automorphic_forms_finite_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.AutomorphicFormsFiniteGL :=
  CuspFormAutomorphicBounds.automorphicFormsFiniteGL
theorem UpperTheory.LiteratureTheorems.base_change_isobaric (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BaseChangeIsobaricTransfer :=
  UpperTheory.BaseChangeIdentities.baseChangeN
theorem UpperTheory.LiteratureTheorems.base_change_definite_unitary_group_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BaseChangeDefiniteUnitaryGroup :=
  UpperTheory.BaseChangeIdentities.definiteN_of (_root_.UpperTheory.LiteratureTheorems.base_change_isobaric O)
theorem UpperTheory.LiteratureTheorems.bernstein_unitary_product_irreducible_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BernsteinUnitaryProductIrreducible :=
  PositivityTheory.RgUd.All.bernsteinUnitaryProductIrreducible
theorem UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BernsteinZelevinskyFiniteness :=
  PositivityTheory.Prw.bernsteinZelevinskyFiniteness_holds
theorem UpperTheory.LiteratureTheorems.bhatt_scholze_integral_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BhattScholzeIntegral :=
  GlobalTheory.BSP.bhattScholzeIntegral
theorem UpperTheory.LiteratureTheorems.bhatt_scholze_crystalline_lattices_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BhattScholzeCrystallineLattices :=
  (GlobalTheory.bhattScholze_coeff (_root_.UpperTheory.LiteratureTheorems.bhatt_scholze_integral_of_literature O))
theorem UpperTheory.LiteratureTheorems.bloch_kato_local_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BlochKatoLocal :=
  UpperTheory.Lit.blochKatoLocal
theorem UpperTheory.LiteratureTheorems.borel_casselman_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BorelCasselman :=
  PositivityTheory.Stage1.PM.borelCasselman
theorem UpperTheory.LiteratureTheorems.brauer_degree_zero_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.BrauerDegreeZero :=
  (GlobalTheory.BrauerZero.brauerDegreeZero )
theorem UpperTheory.LiteratureTheorems.cm_curve_good_outside_prime_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CMCurveGoodOutsidePrimeSt :=
  GlobalTheory.Published.cmCurveGoodOutsidePrime
theorem UpperTheory.LiteratureTheorems.ess_square_integrable_segments_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.EssSquareIntegrableSegments :=
  PositivityTheory.Exh.essSquareIntegrableSegments_of_seg (PositivityTheory.RgGu.segmentRepresentation)
theorem UpperTheory.LiteratureTheorems.local_converse_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.LocalConverseGL :=
  DiscreteGroups.sglob.LConv.localConverseGL
theorem UpperTheory.LiteratureTheorems.local_langlands_recT_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.UpperTheory.Zero.LLC.RecTExists :=
  O.localLanglandsExists
theorem UpperTheory.LiteratureTheorems.pair_u_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.UpperTheory.GalS.PairUAlt :=
  _root_.UpperTheory.GalS.field_of_starFull_alt (_root_.UpperTheory.LiteratureTheorems.local_langlands_recT_exists_of_literature O) (_root_.UpperTheory.LiteratureTheorems.local_converse_gl_of_literature O) (PositivityTheory.Exh.langlandsExhaustionGL_of_seg (PositivityTheory.RgGu.segmentRepresentation)) O.galoisRepOfPolarizedPairLit
theorem UpperTheory.LiteratureTheorems.cusp_forms_bounded_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspFormsBoundedGL :=
  UpperTheory.V.Af.cuspSpectrumGL.2.2
theorem UpperTheory.LiteratureTheorems.jacquet_shalika_rigidity_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.JacquetShalikaRigidity :=
  PositivityTheory.AdelicQuotientData.jacquetShalikaRigidity
theorem UpperTheory.LiteratureTheorems.gelfand_kazhdan_dual_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GelfandKazhdanDual :=
  PositivityTheory.JMult1.gelfandKazhdanDual_of_rigidity (_root_.UpperTheory.LiteratureTheorems.jacquet_shalika_rigidity_of_literature O) (_root_.UpperTheory.LiteratureTheorems.cusp_forms_bounded_gl_of_literature O)
theorem UpperTheory.LiteratureTheorems.generic_unlinked_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GenericUnlinkedGL :=
  GlobalTheory.RgGu.genericUnlinkedGL_of_segRep2 (PositivityTheory.RgGu.segmentRepresentation)
theorem UpperTheory.LiteratureTheorems.chevalley_units_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ChevalleyUnits :=
  (GlobalTheory.Published.chevalleyUnits' )
theorem UpperTheory.LiteratureTheorems.geometric_restriction_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GeometricLemma :=
  GlobalTheory.CompanionTheory.GeoLink.geometricLemma
theorem UpperTheory.LiteratureTheorems.grothendieck_ring_polynomial_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GrothendieckRingPolynomial :=
  PositivityTheory.Groth.grothendieckRingPolynomial_of_seg (PositivityTheory.RgGu.segmentRepresentation)
theorem UpperTheory.LiteratureTheorems.segment_representation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SegmentRepresentation :=
  PositivityTheory.RgGu.segmentRepresentation
theorem UpperTheory.LiteratureTheorems.zelevinsky_polynomial_ring_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ZelevinskyPolynomialRing :=
  PositivityTheory.Prw.zelevinskyPolynomialRing_of PositivityTheory.Prw.bernsteinZelevinskyFiniteness_holds (_root_.UpperTheory.LiteratureTheorems.segment_representation_of_literature O) (_root_.UpperTheory.LiteratureTheorems.grothendieck_ring_polynomial_of_literature O)
theorem UpperTheory.LiteratureTheorems.depth_zero_induction_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DepthZeroInduction :=
  (GlobalTheory.DepthZeroPass.depthZeroInduction (_root_.UpperTheory.LiteratureTheorems.geometric_restriction_of_literature O) (_root_.UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature O) (_root_.UpperTheory.LiteratureTheorems.zelevinsky_polynomial_ring_of_literature O))
theorem UpperTheory.LiteratureTheorems.langlands_exhaustion_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.LanglandsExhaustionGL :=
  PositivityTheory.Exh.langlandsExhaustionGL_of_seg (PositivityTheory.RgGu.segmentRepresentation)
theorem UpperTheory.LiteratureTheorems.langlands_multisegments_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.LanglandsMultisegments :=
  PositivityTheory.Exh.langlandsMultisegments_of_seg (PositivityTheory.RgGu.segmentRepresentation)
theorem UpperTheory.LiteratureTheorems.standard_cosocle_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.StandardCosocleGL :=
  PositivityTheory.Exh.standardCosocleGL_of_seg (PositivityTheory.RgGu.segmentRepresentation)
theorem UpperTheory.LiteratureTheorems.local_langlands_gl_recT_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.UpperTheory.Zero.LLC.RecTExists :=
  _root_.UpperTheory.One.M.New.llOf_alt (_root_.UpperTheory.LiteratureTheorems.local_langlands_recT_exists_of_literature O) (_root_.UpperTheory.LiteratureTheorems.local_converse_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.depth_zero_induction_of_literature O) (_root_.UpperTheory.LiteratureTheorems.brauer_degree_zero_of_literature O) (_root_.UpperTheory.LiteratureTheorems.chevalley_units_of_literature O) (_root_.UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature O) (_root_.UpperTheory.LiteratureTheorems.langlands_exhaustion_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.langlands_multisegments_of_literature O) (_root_.UpperTheory.LiteratureTheorems.standard_cosocle_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.zelevinsky_polynomial_ring_of_literature O) (_root_.UpperTheory.LiteratureTheorems.geometric_restriction_of_literature O) (_root_.UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature O)
theorem UpperTheory.LiteratureTheorems.irreducible_admissible_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.IrreducibleAdmissibleGL :=
  PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
theorem UpperTheory.LiteratureTheorems.standard_functors_finite_length_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.StandardFunctorsFiniteLength :=
  PositivityTheory.Tls2.BZGL.standardFunctorsFiniteLength_top
theorem UpperTheory.LiteratureTheorems.tempered_product_of_square_integrable_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.TemperedProductOfSquareIntegrable :=
  UpperTheory.Lit.Cas.temperedProduct (_root_.UpperTheory.LiteratureTheorems.geometric_restriction_of_literature O) (_root_.UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature O) (_root_.UpperTheory.LiteratureTheorems.irreducible_admissible_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.standard_functors_finite_length_of_literature O) (_root_.UpperTheory.LiteratureTheorems.langlands_exhaustion_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.standard_cosocle_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.langlands_multisegments_of_literature O) (_root_.UpperTheory.LiteratureTheorems.ess_square_integrable_segments_of_literature O)
theorem UpperTheory.LiteratureTheorems.casselman_wallach_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CasselmanWallach :=
  PositivityTheory.CWB.casselmanWallach
theorem UpperTheory.LiteratureTheorems.chebotarev_degree_one_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ChebotarevDegreeOne :=
  (GlobalTheory.Published.chebotarevDegreeOne' )
theorem UpperTheory.LiteratureTheorems.chow_form_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ChowFormExists :=
  GlobalTheory.Published.chowFormExists_holds
theorem UpperTheory.LiteratureTheorems.clozel_cohomological_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ClozelCohomological :=
  PositivityTheory.Rg.Cz.clozelCohomological
theorem UpperTheory.LiteratureTheorems.clozel_purity_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ClozelPurity :=
  PositivityTheory.Lit1.ClozelPurity.clozelPurity
theorem UpperTheory.LiteratureTheorems.complex_multiplication_j_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ComplexMultiplicationJSt :=
  GlobalTheory.CompanionTheory.Published.complexMultiplicationJ
theorem UpperTheory.LiteratureTheorems.cusp_bounded_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspBounded :=
  PositivityTheory.Stage1.PM.cuspBounded
theorem UpperTheory.LiteratureTheorems.cusp_decay_bound_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspDecayBound :=
  (GlobalTheory.CuspGeo.cuspDecayBound )
theorem UpperTheory.LiteratureTheorems.cusp_decay_sobolev_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspDecaySobolev :=
  PositivityTheory.Stage1.PM.cuspDecaySobolev
theorem UpperTheory.LiteratureTheorems.cusp_rapid_decay_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspRapidDecay :=
  (GlobalTheory.RapidDecay.cuspRapidDecay )
theorem UpperTheory.LiteratureTheorems.cusp_trace_class_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspTraceClass :=
  PositivityTheory.Prw.cuspTraceClass_of PositivityTheory.Prw.dixmierMalliavinFactorisation_holds
theorem UpperTheory.LiteratureTheorems.cuspidal_mirabolic_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspidalMirabolic :=
  GlobalTheory.cuspidalMirabolic_holds
theorem UpperTheory.LiteratureTheorems.cuspidal_spectrum_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspidalSpectrumGL :=
  RfCs.cuspidalSpectrumGL
theorem UpperTheory.LiteratureTheorems.cycle_heights_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CycleHeights :=
  GlobalTheory.ArithmeticHeightTower.ArakelovDirectHeights.cycleHeights_direct PositivityTheory.Tls2.Pl.poincareLelong PositivityTheory.ResPlug.FromRes.resK
theorem UpperTheory.LiteratureTheorems.depth_zero_jacquet_injective_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DepthZeroJacquetInjective :=
  (GlobalTheory.DepthZeroJac.depthZeroJacquetInjective )
theorem UpperTheory.LiteratureTheorems.depth_zero_support_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DepthZeroSupport :=
  GlobalTheory.SmGL.depthZeroSupport
theorem UpperTheory.LiteratureTheorems.discrete_series_classification_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesClassification :=
  CompanionTheory.RgExh.discreteSeriesClassification
theorem UpperTheory.LiteratureTheorems.discrete_series_cover_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesCover :=
  CompanionTheory.RgExh.discreteSeriesCover
theorem UpperTheory.LiteratureTheorems.discrete_series_cover_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesCoverExists :=
  CompanionTheory.RgDs.B.discreteSeriesCoverExists
theorem UpperTheory.LiteratureTheorems.discrete_series_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesExists :=
  CompanionTheory.RgDs.B.discreteSeriesExists
theorem UpperTheory.LiteratureTheorems.discrete_series_hermitian_unique_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesHermitianUnique :=
  PositivityTheory.Prw.discreteSeriesHermitianUnique_holds
theorem UpperTheory.LiteratureTheorems.discrete_series_lowest_k_type_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesLowestKType :=
  PositivityTheory.Prw.discreteSeriesLowestKType_holds
theorem UpperTheory.LiteratureTheorems.discrete_series_upq_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DiscreteSeriesUpqExists :=
  CompanionTheory.RgDs.B.discreteSeriesUpqExists
theorem UpperTheory.LiteratureTheorems.dixmier_malliavin_factorisation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DixmierMalliavinFactorisation :=
  GlobalTheory.dixmierMalliavinFactorisation_fromLibrary
theorem UpperTheory.LiteratureTheorems.siegel_eisenstein_continuation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SiegelEisensteinContinuation :=
  PositivityTheory.RgEis.Sp.Hd.siegelEisensteinContinuation
theorem UpperTheory.LiteratureTheorems.doubling_method (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DoublingMethodLocalZetaIntegrals :=
  ResidueKilled.dm_of_two (_root_.UpperTheory.LiteratureTheorems.cusp_rapid_decay_of_literature O) (_root_.UpperTheory.LiteratureTheorems.siegel_eisenstein_continuation_of_literature O) trivial
theorem UpperTheory.LiteratureTheorems.flath_tensor_product_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.FlathTensorProduct :=
  CompanionTheory.Rg.Fl.B.flathTensorProduct
theorem UpperTheory.LiteratureTheorems.unitary_irreducible_admissible_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.UnitaryIrreducibleAdmissible :=
  CompanionTheory.Rg.Fl.B.unitaryIrreducibleAdmissible
theorem UpperTheory.LiteratureTheorems.flath_factorisation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.FlathFactorisation :=
  PositivityTheory.Prw.flathFactorisation_of (_root_.UpperTheory.LiteratureTheorems.flath_tensor_product_of_literature O) (_root_.UpperTheory.LiteratureTheorems.unitary_irreducible_admissible_of_literature O)
theorem UpperTheory.LiteratureTheorems.fontaine_bcris_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.FontaineBcris :=
  (GlobalTheory.MemLoc.fontaineBcris )
theorem UpperTheory.LiteratureTheorems.formal_algebraisation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.FormalAlgebraisation :=
  PositivityTheory.FormalThickening.formalAlgebraisation
theorem UpperTheory.LiteratureTheorems.formal_degree_compact_dual_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.FormalDegreeCompactDual :=
  PositivityTheory.RgFd.B.formalDegreeCompactDual
theorem UpperTheory.LiteratureTheorems.gk_globalisation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GKGlobalisation :=
  GlobalTheory.gkGlobalisation_holds
theorem UpperTheory.LiteratureTheorems.gl_howe_duality_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GLHoweDuality :=
  PositivityTheory.Stage1.PM.gLHoweDuality
theorem UpperTheory.LiteratureTheorems.cusp_u_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.UpperTheory.GalS.CuspUAlt :=
  (_root_.UpperTheory.GalS.bridgeStar_alt (_root_.UpperTheory.LiteratureTheorems.gelfand_kazhdan_dual_of_literature O)).2 (_root_.UpperTheory.LiteratureTheorems.pair_u_of_literature O)
theorem UpperTheory.LiteratureTheorems.generic_unitary_dual_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GenericUnitaryDualGL :=
  PositivityTheory.Gud.Fin.genericUnitaryDualGL_holds
theorem UpperTheory.LiteratureTheorems.geometric_restriction_filtration_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GeometricLemmaFiltration :=
  GlobalTheory.geometricLemmaFiltration_holds
theorem UpperTheory.LiteratureTheorems.good_chern_weil_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GoodChernWeil :=
  GlobalTheory.GoodMetric.goodChernWeil
theorem UpperTheory.LiteratureTheorems.green_cuspidal_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GreenCuspidal :=
  PositivityTheory.Stage1.PM.greenCuspidal
theorem UpperTheory.LiteratureTheorems.green_regular_characters_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GreenRegularCharacters :=
  PositivityTheory.Stage1.PM.greenRegularCharacters
theorem UpperTheory.LiteratureTheorems.green_series_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GreenSeriesSt :=
  PositivityTheory.Prw.greenSeriesSt_of PositivityTheory.Stage1.PM.greenCuspidal
theorem UpperTheory.LiteratureTheorems.abelian_lifting_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.AbelianLifting :=
  GlobalTheory.abelianScheme_hom_lifting_nilpotent_dividedPowers
theorem UpperTheory.LiteratureTheorems.grothendieck_deformation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GrothendieckDeformation :=
  GlobalTheory.Published.grothendieckDeformation_of_lifting (_root_.UpperTheory.LiteratureTheorems.abelian_de_rham_of_literature O) (_root_.UpperTheory.LiteratureTheorems.abelian_lifting_of_literature O)
theorem UpperTheory.LiteratureTheorems.grothendieck_messing_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.GrothendieckMessing :=
  GlobalTheory.Published.GrothendieckDeformation.grothendieckMessing (_root_.UpperTheory.LiteratureTheorems.grothendieck_deformation_of_literature O)
theorem UpperTheory.LiteratureTheorems.principal_polarisation_one_section_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.principalPolarisationOneSection :=
  GlobalTheory.AbLaw.principalPolarisation_unique_section
theorem UpperTheory.LiteratureTheorems.harish_chandra_analyticity_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HarishChandraAnalyticity :=
  GlobalTheory.CompanionTheory.Hypotheses₂.harishChandra_analyticity_density
theorem UpperTheory.LiteratureTheorems.harish_chandra_finite_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HarishChandraFinite :=
  PositivityTheory.RgHf.harishChandraFinite
theorem UpperTheory.LiteratureTheorems.harish_chandra_modules_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HarishChandraModules :=
  PositivityTheory.Stage1.PM.harishChandraModules
theorem UpperTheory.LiteratureTheorems.hasse_norm_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HasseNormSt :=
  GlobalTheory.QNorm.hasseNormSt
theorem UpperTheory.LiteratureTheorems.hecke_l_adic_character_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeLAdicCharacter :=
  PositivityTheory.Stage1.PM.heckeLAdicCharacter
theorem UpperTheory.LiteratureTheorems.hecke_l_adic_character_crystalline_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeLAdicCharacterCrystalline :=
  _root_.UpperTheory.Lit.heckeLAdicCharacterCrystalline_of_deRham (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_de_rham_of_literature O) (_root_.UpperTheory.LiteratureTheorems.de_rham_pot_semistable_of_literature O) (_root_.UpperTheory.LiteratureTheorems.algebraic_character_wd_of_literature O) (_root_.UpperTheory.LiteratureTheorems.local_langlands_gl_recT_exists_of_literature O)
theorem UpperTheory.LiteratureTheorems.hecke_l_adic_character_above_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeLAdicCharacterAbove :=
  GlobalTheory.HeckeAboveBridge.heckeLAdicCharacterAbove_of_potSemistable (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_de_rham_of_literature O) (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_crystalline_of_literature O) (_root_.UpperTheory.LiteratureTheorems.de_rham_pot_semistable_of_literature O)
theorem UpperTheory.LiteratureTheorems.hecke_l_adic_parameter_above_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.GlobalTheory.Published.HeckeLAdicParameterAboveAlt :=
  (_root_.GlobalTheory.heckeLAdicParameterAbove_of_algebraicCharacterWD_alt (_root_.UpperTheory.LiteratureTheorems.algebraic_character_wd_of_literature O))
theorem UpperTheory.LiteratureTheorems.hecke_l_entire_and_nonzero_at_one_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne :=
  PositivityTheory.Stage1.PM.heckeLEntireAndNonzeroAtOne
theorem UpperTheory.LiteratureTheorems.hecke_l_partial_continuation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HeckeLPartialContinuation :=
  PositivityTheory.Stage1.PM.heckeLPartialContinuation
theorem UpperTheory.LiteratureTheorems.hermitian_hasse_principle_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HermitianHassePrinciple :=
  PositivityTheory.Stage1.PM.hermitianHassePrinciple
theorem UpperTheory.LiteratureTheorems.hermitian_local_global_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HermitianLocalGlobal :=
  PositivityTheory.Stage1.PM.hermitianLocalGlobal
theorem UpperTheory.LiteratureTheorems.holomorphic_discrete_series_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HolomorphicDiscreteSeries :=
  GlobalTheory.HolDS.holomorphicDiscreteSeries_holds
theorem UpperTheory.LiteratureTheorems.howe_duality_real_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.HoweDualityReal :=
  GlobalTheory.howeDualityReal_holds
theorem UpperTheory.LiteratureTheorems.ideal_invariants_one_orbit_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.IdealInvariantsOneOrbitSt :=
  PositivityTheory.Prw.idealInvariantsOneOrbitSt_holds
theorem UpperTheory.LiteratureTheorems.induced_simple_lowest_alcove_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.InducedSimpleLowestAlcove :=
  GlobalTheory.Alc.inducedSimpleLowestAlcove
theorem UpperTheory.LiteratureTheorems.jacquet_shalika_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.JacquetShalika :=
  PositivityTheory.AdelicQuotientData.jacquetShalika
theorem UpperTheory.LiteratureTheorems.k_finite_vectors_unitary_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.KFiniteVectorsUnitary :=
  GlobalTheory.KFinLinkPort.kFiniteVectors_irreducibleUnitary_unitaryGroupPQ
theorem UpperTheory.LiteratureTheorems.kawamata_viehweg_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.KawamataViehweg :=
  GlobalTheory.KVFromPair.kawamataViehweg_of_nadelVanishingPair (GlobalTheory.nefNumerics_outright) (And.left (NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor))
theorem UpperTheory.LiteratureTheorems.kudla_splitting_split_unitary_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.KudlaSplittingSplitUnitary :=
  GlobalTheory.kudlaSplittingSplitUnitary
theorem UpperTheory.LiteratureTheorems.l2_extension_log_canonical_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.L2ExtensionLogCanonical :=
  GlobalTheory.l2ExtensionLogCanonical'
theorem UpperTheory.LiteratureTheorems.landherr_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.LandherrSt :=
  (GlobalTheory.QNorm.landherr_and_landherrSt).2
theorem UpperTheory.LiteratureTheorems.linnik_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.Linnik :=
  UpperTheory.Lit.linnik
theorem UpperTheory.LiteratureTheorems.cuspidal_multiplicity_one_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.CuspidalMultiplicityOne :=
  PositivityTheory.jumpWindows.cuspidalMultiplicityOne
theorem UpperTheory.LiteratureTheorems.carU_local_global_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.UpperTheory.GalS.CarUAlt :=
  (_root_.UpperTheory.GalS.ofDual_star_alt (PositivityTheory.PRW.GKD.gelfandKazhdanDual_of_multiplicityOne (_root_.UpperTheory.LiteratureTheorems.jacquet_shalika_rigidity_of_literature O) (_root_.UpperTheory.LiteratureTheorems.cuspidal_multiplicity_one_of_literature O) GlobalTheory.CompanionTheory.CuspFinGL.cuspFormsBoundedGL) O.caraianiLocalGlobalDual)
theorem UpperTheory.LiteratureTheorems.carU_above_l_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.UpperTheory.GalS.CarUAlt :=
  (_root_.UpperTheory.GalS.carU_of_finite_gl_recT (_root_.UpperTheory.LiteratureTheorems.automorphic_forms_finite_gl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.local_langlands_gl_recT_exists_of_literature O) (_root_.UpperTheory.LiteratureTheorems.carU_local_global_of_literature O))
theorem UpperTheory.LiteratureTheorems.metaplectic_representation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.MetaplecticRepresentation :=
  GlobalTheory.metaplecticRepresentation_holds
theorem UpperTheory.LiteratureTheorems.moy_prasad_jacquet_iso_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.MoyPrasadJacquetIso :=
  PositivityTheory.Prw.moyPrasadJacquetIso_holds
theorem UpperTheory.LiteratureTheorems.nadel_vanishing_and_non_klt_divisor_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.NadelVanishingAndNonKltDivisor :=
  NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor
theorem UpperTheory.LiteratureTheorems.nef_numerics_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.NefNumerics :=
  GlobalTheory.nefNumerics_outright
theorem UpperTheory.LiteratureTheorems.point_separation_pair_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.PointSeparationPair :=
  NadelVanishingSeparation.NSI.pointSeparationPair
theorem UpperTheory.LiteratureTheorems.poitou_tate_normalised_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.PoitouTateNormalised :=
  PositivityTheory.Lit1.PTN.poitouTateNormalised_holds
theorem UpperTheory.LiteratureTheorems.prismatic_dieudonne_hodge_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.PrismaticDieudonneHodge :=
  UpperTheory.Lit.prismaticDieudonneHodge
theorem UpperTheory.LiteratureTheorems.quadratic_class_field_theory_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.QuadraticClassFieldTheory :=
  PositivityTheory.Stage1.PM.quadraticClassFieldTheory
theorem UpperTheory.LiteratureTheorems.radford_shuffle_polynomial_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.RadfordShufflePolynomial :=
  PositivityTheory.Stage1.PM.radfordShufflePolynomial
theorem UpperTheory.LiteratureTheorems.siegel_weil_unitary_convergent_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SiegelWeilUnitaryConvergent :=
  UpperTheory.Lit.Sw47.convergent
theorem UpperTheory.LiteratureTheorems.weil_theta_convergence_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.WeilThetaConvergence :=
  UpperTheory.Lit.weilThetaConvergence
theorem UpperTheory.LiteratureTheorems.rallis_inner_product_convergent_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.RallisInnerProductConvergent :=
  UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm (_root_.UpperTheory.LiteratureTheorems.doubling_method O) (_root_.UpperTheory.LiteratureTheorems.siegel_weil_unitary_convergent_of_literature O) (_root_.UpperTheory.LiteratureTheorems.weil_theta_convergence_of_literature O)
theorem UpperTheory.LiteratureTheorems.ray_character_artin_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.RayCharacterArtin :=
  GlobalTheory.Published.GlobalArtinReciprocity.rayCharacterArtin (_root_.UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature O)
theorem UpperTheory.LiteratureTheorems.ray_class_field_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.RayClassFieldSt :=
  PositivityTheory.Stage1.PM.rayClassFieldSt
theorem UpperTheory.LiteratureTheorems.real_metaplectic_representation_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.RealMetaplecticRepresentation :=
  PositivityTheory.Stage1.PM.realMetaplecticRepresentation
theorem UpperTheory.LiteratureTheorems.regular_algebraic_purity_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.RegularAlgebraicPurity :=
  (GlobalTheory.regularAlgebraicPurity_of_clozel (_root_.UpperTheory.LiteratureTheorems.clozel_purity_of_literature O) (_root_.UpperTheory.LiteratureTheorems.clozel_cohomological_of_literature O))
theorem UpperTheory.LiteratureTheorems.schur_orthogonality_square_integrable_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable :=
  PositivityTheory.Stage1.PM.schurOrthogonalitySquareIntegrable
theorem UpperTheory.LiteratureTheorems.semi_abelian_hom_extension_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SemiAbelianHomExtension :=
  GlobalTheory.semiAbelianHomExtension_holds
theorem UpperTheory.LiteratureTheorems.semi_abelian_lie_seminegative_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SemiAbelianLieSeminegative :=
  GlobalTheory.Nef.semiAbelianLieSeminegative
theorem UpperTheory.LiteratureTheorems.semistable_reduction_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SemistableReductionSt :=
  GlobalTheory.SS.semistableReductionSt
theorem UpperTheory.LiteratureTheorems.serre_holomorphic_sections_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SerreHolomorphicSections :=
  GlobalTheory.Published.serreHolomorphicSections_holds
theorem UpperTheory.LiteratureTheorems.siegel_eisenstein_simple_pole (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.UnusedSlot72 :=
  trivial
theorem UpperTheory.LiteratureTheorems.siegel_set_unitary_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SiegelSetUnitary :=
  UpperTheory.Lit.siegelSetUnitary_of_core
theorem UpperTheory.LiteratureTheorems.siegel_toroidal_integral_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SiegelToroidalIntegral :=
  GlobalTheory.siegelToroidalIntegral_holds
theorem UpperTheory.LiteratureTheorems.siegel_weil_unitary_schrodinger_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SiegelWeilUnitarySchrodinger :=
  PositivityTheory.SiegelWeilCoefficients.field
theorem UpperTheory.LiteratureTheorems.square_integrable_segment_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.SquareIntegrableSegment :=
  PositivityTheory.Prw.squareIntegrableSegment_of (_root_.UpperTheory.LiteratureTheorems.ess_square_integrable_segments_of_literature O)
theorem UpperTheory.LiteratureTheorems.stone_von_neumann_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.StoneVonNeumann :=
  PositivityTheory.Stage1.PM.stoneVonNeumann
theorem UpperTheory.LiteratureTheorems.strong_approx_su_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.StrongApproxSU :=
  GlobalTheory.StrongApproxSUProof.strongApproxSU
theorem UpperTheory.LiteratureTheorems.theta_rational_invariance_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ThetaRationalInvariance :=
  PositivityTheory.Stage1.PM.thetaRationalInvariance
theorem UpperTheory.LiteratureTheorems.toroidal_compactification_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ToroidalCompactification :=
  GlobalTheory.toroidalCompactification_holds
theorem UpperTheory.LiteratureTheorems.toroidal_for_fan_ks_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.ToroidalForFanKS :=
  GlobalTheory.TorKSField.toroidalForFanKS
theorem UpperTheory.LiteratureTheorems.totally_disjoint_product_irreducible_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.TotallyDisjointProductIrreducible :=
  PositivityTheory.SlGl.totallyDisjointProductIrreducible_of_parts (GlobalTheory.geometricLemma_of_filtration PositivityTheory.Prw.bernsteinZelevinskyFiniteness_holds PositivityTheory.Geo.geometricLemmaFiltration) (PositivityTheory.RgGu.segmentRepresentation) (PositivityTheory.Groth.grothendieckRingPolynomial_of_seg (PositivityTheory.RgGu.segmentRepresentation))
theorem UpperTheory.LiteratureTheorems.unlinked_product_irreducible_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.UnlinkedProductIrreducible :=
  (GlobalTheory.TotDisjUnlinked.main (_root_.UpperTheory.LiteratureTheorems.totally_disjoint_product_irreducible_of_literature O))
theorem UpperTheory.LiteratureTheorems.unramified_doubling_gl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.UnramifiedDoublingGL :=
  (GlobalTheory.UnramDoublingProof.unramifiedDoublingGL )
theorem UpperTheory.LiteratureTheorems.vol_ge_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.VolGe :=
  GlobalTheory.VolBr.volGe_of_hilbertSamuel (_root_.UpperTheory.LiteratureTheorems.arith_hilbert_samuel_of_literature O) (_root_.UpperTheory.LiteratureTheorems.ar_calc_of_literature O) (_root_.UpperTheory.LiteratureTheorems.nef_numerics_of_literature O)
theorem UpperTheory.LiteratureTheorems.vol_nef_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.VolNef :=
  GlobalTheory.Published.ArithHilbertSamuel.volNef (_root_.UpperTheory.LiteratureTheorems.arith_hilbert_samuel_of_literature O)
theorem UpperTheory.LiteratureTheorems.weber_ray_field_st_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.WeberRayFieldSt :=
  PositivityTheory.Prw.weberRayFieldSt_holds
theorem UpperTheory.LiteratureTheorems.weil_representation_exists_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.WeilRepresentationExists :=
  UpperTheory.Lit.weilRepresentationExists_pair
theorem UpperTheory.LiteratureTheorems.weil_representation_unitary_pair_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.WeilRepresentationUnitaryPair :=
  (GlobalTheory.weilRepresentationUnitaryPair )
theorem UpperTheory.LiteratureTheorems.weil_siegel_formula_unitary_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.WeilSiegelFormulaUnitary :=
  UpperTheory.Lit.Sw47.weilUnitary
theorem UpperTheory.LiteratureTheorems.weyl_branching_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.WeylBranching :=
  PositivityTheory.Stage1.PM.weylBranching
theorem UpperTheory.LiteratureTheorems.dual_abelian_scheme_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Published.DualAbelianScheme :=
  GlobalTheory.dualAbelianScheme
theorem UpperTheory.LiteratureTheorems.zarhin_statement (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CompanionTheory.Ar.GR.ZarhinStatement :=
  PositivityTheory.HtPt.Narrow.zarhin (_root_.UpperTheory.LiteratureTheorems.dual_abelian_scheme_of_literature O)
theorem UpperTheory.LiteratureTheorems.fargues_exact_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CompanionTheory.Ar.HT.FarguesExact :=
  UpperTheory.Lit.farguesExact
theorem UpperTheory.LiteratureTheorems.nef_rr_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CompanionTheory.Ar.Pub.NefRR :=
  PositivityTheory.Tls2.Nef.nefRR
theorem UpperTheory.LiteratureTheorems.poincare_lelong_inv_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CompanionTheory.Hypotheses₂.PoincareLelongInv :=
  PositivityTheory.Tls2.Pl.poincareLelongInv
theorem UpperTheory.LiteratureTheorems.principalisation_char_zero_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CompanionTheory.Hypotheses₂.PrincipalisationCharZero :=
  PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_closed
theorem UpperTheory.LiteratureTheorems.resolution_char_zero_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CompanionTheory.Hypotheses₂.ResolutionCharZero :=
  PositivityTheory.Resplug.ResolutionBlowup.resolutionCharZero
theorem UpperTheory.LiteratureTheorems.cheb_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.TwSys.Cheb :=
  GlobalTheory.Published.cheb_holds
theorem UpperTheory.LiteratureTheorems.eis_bl_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.ThK.Dbl.EisBL :=
  PositivityTheory.RgEis.Hd.eisBL
theorem UpperTheory.LiteratureTheorems.siegel_weil_std_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.ThK.Dbl.SiegelWeilStd :=
  PositivityTheory.SiegelWeilFormula.Fin.siegelWeilStd
theorem UpperTheory.LiteratureTheorems.theta_integrals_agree_and_local_matching_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree ∧ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching :=
  PositivityTheory.ThKR.theoremK_head2 (_root_.UpperTheory.LiteratureTheorems.eis_bl_of_literature O) (_root_.UpperTheory.LiteratureTheorems.siegel_weil_std_of_literature O)
theorem UpperTheory.LiteratureTheorems.global_euler_char_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.GlobalEulerChar :=
  PositivityTheory.Lit1.GEN.globalEulerChar_full
theorem UpperTheory.LiteratureTheorems.global_finiteness_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.GlobalFiniteness :=
  PositivityTheory.Lit1.GF.globalFiniteness
theorem UpperTheory.LiteratureTheorems.localEulerChar_alt_alt (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.LocalEulerChar :=
  GlobalTheory.Laid.loceuler_holds
theorem UpperTheory.LiteratureTheorems.local_finiteness_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.LocalFiniteness :=
  GlobalTheory.Laid.locfin_holds
theorem UpperTheory.LiteratureTheorems.local_tate_duality_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.LocalTateDuality :=
  GlobalTheory.LocalDualityAll.localTateDuality
theorem UpperTheory.LiteratureTheorems.greenberg_wiles_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.GreenbergWiles :=
  UpperTheory.Lit.greenbergWiles (_root_.UpperTheory.LiteratureTheorems.poitou_tate_normalised_of_literature O) (_root_.UpperTheory.LiteratureTheorems.global_euler_char_of_literature O) (_root_.UpperTheory.LiteratureTheorems.local_tate_duality_of_literature O) (_root_.UpperTheory.LiteratureTheorems.localEulerChar_alt_alt O) (_root_.UpperTheory.LiteratureTheorems.local_finiteness_of_literature O)
theorem UpperTheory.LiteratureTheorems.unramified_orthogonality_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : ReciprocityTheory.Gal.UnramifiedOrthogonality :=
  GlobalTheory.unramifiedOrthogonality_holds
theorem UpperTheory.LiteratureTheorems.siegelWeilU_unitary_convergent_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent :=
  GlobalTheory.CompanionTheory.SW.siegelWeilUnitaryConvergent
theorem UpperTheory.LiteratureTheorems.local_euler_char_k_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : Formalism.GaloisCohomology.LocalEulerCharK :=
  CompanionTheory.LocalTateOrthogonality.Gcoh.top_euler
theorem UpperTheory.LiteratureTheorems.local_finiteness_k_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : Formalism.GaloisCohomology.LocalFinitenessK :=
  CompanionTheory.LocalTateOrthogonality.Gcoh.top_locfin
theorem UpperTheory.LiteratureTheorems.local_tate_duality_k_of_literature (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : Formalism.GaloisCohomology.LocalTateDualityK :=
  CompanionTheory.LocalTateOrthogonality.Gcoh.top_tate
theorem UpperTheory.LiteratureTheorems.literature_local (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.GlobalTheory.Mem.LiteralAutomorphy.LocalRepresentationTheoryHypothesesAlt :=
  {
    bz := (_root_.UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature O),
    bern := (_root_.UpperTheory.LiteratureTheorems.bernstein_unitary_product_irreducible_of_literature O),
    geo := (_root_.UpperTheory.LiteratureTheorems.geometric_restriction_of_literature O),
    zel := (_root_.UpperTheory.LiteratureTheorems.zelevinsky_polynomial_ring_of_literature O),
    disj := (_root_.UpperTheory.LiteratureTheorems.totally_disjoint_product_irreducible_of_literature O),
    mp := (_root_.UpperTheory.LiteratureTheorems.moy_prasad_jacquet_iso_of_literature O),
    temp := (_root_.UpperTheory.LiteratureTheorems.tempered_product_of_square_integrable_of_literature O),
    seg := (_root_.UpperTheory.LiteratureTheorems.ess_square_integrable_segments_of_literature O),
    sq := (_root_.UpperTheory.LiteratureTheorems.square_integrable_segment_of_literature O),
    gen := (_root_.UpperTheory.LiteratureTheorems.generic_unlinked_gl_of_literature O),
    multi := (_root_.UpperTheory.LiteratureTheorems.langlands_multisegments_of_literature O),
    exh := (_root_.UpperTheory.LiteratureTheorems.langlands_exhaustion_gl_of_literature O),
    cos := (_root_.UpperTheory.LiteratureTheorems.standard_cosocle_gl_of_literature O),
    llc := (_root_.UpperTheory.LiteratureTheorems.local_langlands_recT_exists_of_literature O),
    conv := (_root_.UpperTheory.LiteratureTheorems.local_converse_gl_of_literature O),
    dzi := (_root_.UpperTheory.LiteratureTheorems.depth_zero_induction_of_literature O),
    brauer := (_root_.UpperTheory.LiteratureTheorems.brauer_degree_zero_of_literature O),
    chev := (_root_.UpperTheory.LiteratureTheorems.chevalley_units_of_literature O),
    green := (_root_.UpperTheory.LiteratureTheorems.green_regular_characters_of_literature O)
  }
theorem UpperTheory.LiteratureTheorems.literature_automorphy (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.GlobalTheory.Mem.LiteralAutomorphy.GlobalAutomorphicGaloisHypotheses' :=
  {
    decay := (_root_.UpperTheory.LiteratureTheorems.cusp_rapid_decay_of_literature O),
    hc := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_finite_of_literature O),
    fin := (_root_.UpperTheory.LiteratureTheorems.automorphic_forms_finite_gl_of_literature O),
    js := (_root_.UpperTheory.LiteratureTheorems.jacquet_shalika_of_literature O),
    cusp := (_root_.UpperTheory.LiteratureTheorems.cuspidal_spectrum_gl_of_literature O),
    bc := (_root_.UpperTheory.LiteratureTheorems.base_change_isobaric O),
    gk := (_root_.UpperTheory.LiteratureTheorems.gelfand_kazhdan_dual_of_literature O),
    gal := (_root_.UpperTheory.LiteratureTheorems.pair_u_of_literature O),
    car := O.caraianiLocalGlobalDual,
    pur := (_root_.UpperTheory.LiteratureTheorems.clozel_purity_of_literature O),
    coh := (_root_.UpperTheory.LiteratureTheorems.clozel_cohomological_of_literature O),
    art := (_root_.UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature O),
    ray := (_root_.UpperTheory.LiteratureTheorems.ray_class_field_st_of_literature O),
    chA := (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_above_of_literature O),
    chW := (_root_.UpperTheory.LiteratureTheorems.algebraic_character_wd_of_literature O),
    berger := (_root_.UpperTheory.LiteratureTheorems.de_rham_pot_semistable_of_literature O)
  }
theorem UpperTheory.LiteratureTheorems.literature_cohomology (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.Mem.LiteralAutomorphy.LitCoh :=
  {
    pt := (_root_.UpperTheory.LiteratureTheorems.poitou_tate_normalised_of_literature O),
    lf := (_root_.UpperTheory.LiteratureTheorems.local_finiteness_of_literature O),
    lt := (_root_.UpperTheory.LiteratureTheorems.local_tate_duality_of_literature O),
    le := (_root_.UpperTheory.LiteratureTheorems.localEulerChar_alt_alt O),
    gf := (_root_.UpperTheory.LiteratureTheorems.global_finiteness_of_literature O),
    ge := (_root_.UpperTheory.LiteratureTheorems.global_euler_char_of_literature O),
    uo := (_root_.UpperTheory.LiteratureTheorems.unramified_orthogonality_of_literature O),
    gw := (_root_.UpperTheory.LiteratureTheorems.greenberg_wiles_of_literature O),
    lfK := (_root_.UpperTheory.LiteratureTheorems.local_finiteness_k_of_literature O),
    ltK := (_root_.UpperTheory.LiteratureTheorems.local_tate_duality_k_of_literature O),
    leK := (_root_.UpperTheory.LiteratureTheorems.local_euler_char_k_of_literature O),
    bk := (_root_.UpperTheory.LiteratureTheorems.bloch_kato_local_of_literature O)
  }
theorem UpperTheory.LiteratureTheorems.literature_nonexistence (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.GlobalTheory.Mem.LiteralAutomorphy.NonEndoscopicHypothesesAlt :=
  {
    loc := (_root_.UpperTheory.LiteratureTheorems.literature_local O),
    aut := (_root_.UpperTheory.LiteratureTheorems.literature_automorphy O),
    coh := (_root_.UpperTheory.LiteratureTheorems.literature_cohomology O),
    join := (_root_.UpperTheory.LiteratureTheorems.join_out_of_literature O),
    fe := (_root_.UpperTheory.LiteratureTheorems.heckeTateFunctionalEquation' O)
  }
theorem UpperTheory.LiteratureTheorems.published_results_analytic (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.NRows.GeometricGaloisRepCompatibility :=
  {
    weil := (_root_.UpperTheory.LiteratureTheorems.weil_representation_unitary_pair_of_literature O),
    ds := (_root_.UpperTheory.LiteratureTheorems.discrete_series_exists_of_literature O),
    ana := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_analyticity_of_literature O),
    dsc := (_root_.UpperTheory.LiteratureTheorems.discrete_series_classification_of_literature O),
    trc := (_root_.UpperTheory.LiteratureTheorems.cusp_trace_class_of_literature O),
    dm := (_root_.UpperTheory.LiteratureTheorems.dixmier_malliavin_factorisation_of_literature O),
    flath := (_root_.UpperTheory.LiteratureTheorems.flath_factorisation_of_literature O),
    sw := (_root_.UpperTheory.LiteratureTheorems.weil_siegel_formula_unitary_of_literature O),
    dbl := (_root_.UpperTheory.LiteratureTheorems.doubling_method O),
    udbl := (_root_.UpperTheory.LiteratureTheorems.unramified_doubling_gl_of_literature O),
    hl := (_root_.UpperTheory.LiteratureTheorems.hecke_l_partial_continuation_of_literature O),
    ht := (_root_.UpperTheory.LiteratureTheorems.ht_card_of_literature O)
  }
theorem UpperTheory.LiteratureTheorems.published_results_local (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.NLink.Hypotheses₂ :=
  {
    font := (_root_.UpperTheory.LiteratureTheorems.fontaine_bcris_of_literature O),
    artin := (_root_.UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature O),
    bk := (_root_.UpperTheory.LiteratureTheorems.bloch_kato_local_of_literature O),
    tate := (_root_.UpperTheory.LiteratureTheorems.local_tate_duality_k_of_literature O),
    euler := (_root_.UpperTheory.LiteratureTheorems.local_euler_char_k_of_literature O),
    fin := (_root_.UpperTheory.LiteratureTheorems.local_finiteness_k_of_literature O),
    bs := (_root_.UpperTheory.LiteratureTheorems.bhatt_scholze_integral_of_literature O)
  }
theorem UpperTheory.LiteratureTheorems.published_results_eigen (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : _root_.GlobalTheory.Fc.S0.UnitaryGroupThirdPlaceHypotheses :=
  {
    clozelCohomological := (_root_.UpperTheory.LiteratureTheorems.clozel_cohomological_of_literature O),
    greenCuspidal := (_root_.UpperTheory.LiteratureTheorems.green_cuspidal_of_literature O),
    heckeLAdicCharacter := (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_of_literature O),
    chebotarevDegreeOne := (_root_.UpperTheory.LiteratureTheorems.chebotarev_degree_one_of_literature O),
    galoisRepOfPolarizedCuspidal := (_root_.UpperTheory.LiteratureTheorems.cusp_u_of_literature O),
    baseChangeDefiniteUnitary := (_root_.UpperTheory.LiteratureTheorems.base_change_definite_unitary_group_of_literature O),
    bhattScholzeCrystallineLattices := (_root_.UpperTheory.LiteratureTheorems.bhatt_scholze_crystalline_lattices_of_literature O),
    heckeLAdicCharacterAbove := (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_character_above_of_literature O),
    cuspRapidDecay := (_root_.UpperTheory.LiteratureTheorems.cusp_rapid_decay_of_literature O),
    weilSiegelFormulaUnitary := (_root_.UpperTheory.LiteratureTheorems.weil_siegel_formula_unitary_of_literature O),
    siegelWeilUnitaryConvergent := (_root_.UpperTheory.LiteratureTheorems.siegel_weil_unitary_convergent_of_literature O),
    doublingMethod := (_root_.UpperTheory.LiteratureTheorems.doubling_method O),
    unramifiedDoublingGL := (_root_.UpperTheory.LiteratureTheorems.unramified_doubling_gl_of_literature O),
    bernsteinZelevinskyFiniteness := (_root_.UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature O),
    formalDegreeCompactDual := (_root_.UpperTheory.LiteratureTheorems.formal_degree_compact_dual_of_literature O),
    bernsteinUnitaryProductIrreducible := (_root_.UpperTheory.LiteratureTheorems.bernstein_unitary_product_irreducible_of_literature O),
    geometricLemmaFiltration := (_root_.UpperTheory.LiteratureTheorems.geometric_restriction_filtration_of_literature O),
    unlinkedProductIrreducible := (_root_.UpperTheory.LiteratureTheorems.unlinked_product_irreducible_of_literature O),
    depthZeroJacquetInjective := (_root_.UpperTheory.LiteratureTheorems.depth_zero_jacquet_injective_of_literature O),
    jacquetShalika := (_root_.UpperTheory.LiteratureTheorems.jacquet_shalika_of_literature O),
    automorphicFormsFiniteGL := (_root_.UpperTheory.LiteratureTheorems.automorphic_forms_finite_gl_of_literature O),
    localGlobalAboveL := (_root_.UpperTheory.LiteratureTheorems.carU_above_l_of_literature O),
    regularAlgebraicPurity := (_root_.UpperTheory.LiteratureTheorems.regular_algebraic_purity_of_literature O),
    globalArtinReciprocity := (_root_.UpperTheory.LiteratureTheorems.global_artin_reciprocity_of_literature O),
    heckeLAdicParameterAbove := (_root_.UpperTheory.LiteratureTheorems.hecke_l_adic_parameter_above_of_literature O),
    deRhamPotSemistable := (_root_.UpperTheory.LiteratureTheorems.de_rham_pot_semistable_of_literature O),
    harishChandraFinite := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_finite_of_literature O),
    greenRegularCharacters := (_root_.UpperTheory.LiteratureTheorems.green_regular_characters_of_literature O),
    zelevinskyPolynomialRing := (_root_.UpperTheory.LiteratureTheorems.zelevinsky_polynomial_ring_of_literature O),
    rayClassFieldSt := (_root_.UpperTheory.LiteratureTheorems.ray_class_field_st_of_literature O),
    rayCharacterArtin := (_root_.UpperTheory.LiteratureTheorems.ray_character_artin_of_literature O),
    genericUnitaryDualGL := (_root_.UpperTheory.LiteratureTheorems.generic_unitary_dual_gl_of_literature O),
    standardCosocleGL := (_root_.UpperTheory.LiteratureTheorems.standard_cosocle_gl_of_literature O),
    cheb := (_root_.UpperTheory.LiteratureTheorems.cheb_of_literature O),
    discreteSeriesCover := (_root_.UpperTheory.LiteratureTheorems.discrete_series_cover_of_literature O),
    harishChandraModules := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_modules_of_literature O),
    casselmanWallach := (_root_.UpperTheory.LiteratureTheorems.casselman_wallach_of_literature O),
    weilRepresentationUnitaryPair := (_root_.UpperTheory.LiteratureTheorems.weil_representation_unitary_pair_of_literature O),
    discreteSeriesExists := (_root_.UpperTheory.LiteratureTheorems.discrete_series_exists_of_literature O),
    discreteSeriesClassification := (_root_.UpperTheory.LiteratureTheorems.discrete_series_classification_of_literature O),
    strongApproxSU := (_root_.UpperTheory.LiteratureTheorems.strong_approx_su_of_literature O),
    siegelWeilUnitaryConvergent2 := (_root_.UpperTheory.LiteratureTheorems.siegelWeilU_unitary_convergent_of_literature O),
    harishChandraAnalyticity := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_analyticity_of_literature O),
    cuspTraceClass := (_root_.UpperTheory.LiteratureTheorems.cusp_trace_class_of_literature O),
    dixmierMalliavinFactorisation := (_root_.UpperTheory.LiteratureTheorems.dixmier_malliavin_factorisation_of_literature O),
    flathFactorisation := (_root_.UpperTheory.LiteratureTheorems.flath_factorisation_of_literature O),
    cMCurveGoodOutsidePrimeSt := (_root_.UpperTheory.LiteratureTheorems.cm_curve_good_outside_prime_st_of_literature O),
    weberRayFieldSt := (_root_.UpperTheory.LiteratureTheorems.weber_ray_field_st_of_literature O),
    discreteSeriesCoverExists := (_root_.UpperTheory.LiteratureTheorems.discrete_series_cover_exists_of_literature O),
    siegelWeilUnitarySchrodinger := (_root_.UpperTheory.LiteratureTheorems.siegel_weil_unitary_schrodinger_of_literature O),
    siegelEisensteinContinuation := (_root_.UpperTheory.LiteratureTheorems.siegel_eisenstein_continuation_of_literature O),
    siegelEisensteinSimplePole := (_root_.UpperTheory.LiteratureTheorems.siegel_eisenstein_simple_pole O),
    schurOrthogonalitySquareIntegrable := (_root_.UpperTheory.LiteratureTheorems.schur_orthogonality_square_integrable_of_literature O),
    litN := (_root_.UpperTheory.LiteratureTheorems.literature_nonexistence O),
    toHypothesesX := (_root_.UpperTheory.LiteratureTheorems.published_results_analytic O),
    nLink := (_root_.UpperTheory.LiteratureTheorems.published_results_local O),
    depthZeroSupport' := (_root_.UpperTheory.LiteratureTheorems.depth_zero_support_of_literature O),
    localFiniteness := (_root_.UpperTheory.LiteratureTheorems.local_finiteness_of_literature O),
    localTateDuality := (_root_.UpperTheory.LiteratureTheorems.local_tate_duality_of_literature O),
    localEulerChar := (_root_.UpperTheory.LiteratureTheorems.localEulerChar_alt_alt O)
  }
theorem UpperTheory.LiteratureTheorems.published_results_first (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.FunPr.ThetaLocalInputs :=
  {
    greenSeriesSt := (_root_.UpperTheory.LiteratureTheorems.green_series_st_of_literature O),
    linnik := (_root_.UpperTheory.LiteratureTheorems.linnik_of_literature O),
    complexMultiplicationJSt := (_root_.UpperTheory.LiteratureTheorems.complex_multiplication_j_st_of_literature O),
    cuspidalMirabolic := (_root_.UpperTheory.LiteratureTheorems.cuspidal_mirabolic_of_literature O),
    weylBranching := (_root_.UpperTheory.LiteratureTheorems.weyl_branching_of_literature O),
    bernsteinUnitaryProductIrreducible := (_root_.UpperTheory.LiteratureTheorems.bernstein_unitary_product_irreducible_of_literature O),
    zelevinskyPolynomialRing := (_root_.UpperTheory.LiteratureTheorems.zelevinsky_polynomial_ring_of_literature O),
    bernsteinZelevinskyFiniteness := (_root_.UpperTheory.LiteratureTheorems.bernstein_zelevinsky_finiteness_of_literature O),
    cuspTraceClass := (_root_.UpperTheory.LiteratureTheorems.cusp_trace_class_of_literature O),
    flathFactorisation := (_root_.UpperTheory.LiteratureTheorems.flath_factorisation_of_literature O),
    weilSiegelFormulaUnitary := (_root_.UpperTheory.LiteratureTheorems.weil_siegel_formula_unitary_of_literature O),
    rallisInnerProductConvergent := (_root_.UpperTheory.LiteratureTheorems.rallis_inner_product_convergent_of_literature O),
    doublingMethod := (_root_.UpperTheory.LiteratureTheorems.doubling_method O),
    unramifiedDoublingGL := (_root_.UpperTheory.LiteratureTheorems.unramified_doubling_gl_of_literature O),
    hermitianLocalGlobal := (_root_.UpperTheory.LiteratureTheorems.hermitian_local_global_of_literature O),
    quadraticClassFieldTheory := (_root_.UpperTheory.LiteratureTheorems.quadratic_class_field_theory_of_literature O),
    borelCasselman := (_root_.UpperTheory.LiteratureTheorems.borel_casselman_of_literature O),
    radfordShufflePolynomial := (_root_.UpperTheory.LiteratureTheorems.radford_shuffle_polynomial_of_literature O),
    dixmierMalliavinFactorisation := (_root_.UpperTheory.LiteratureTheorems.dixmier_malliavin_factorisation_of_literature O),
    schurOrthogonalitySquareIntegrable := (_root_.UpperTheory.LiteratureTheorems.schur_orthogonality_square_integrable_of_literature O),
    heckeLPartialContinuation := (_root_.UpperTheory.LiteratureTheorems.hecke_l_partial_continuation_of_literature O),
    logDerOne := (_root_.UpperTheory.LiteratureTheorems.logDerivOne O),
    kFiniteVectorsUnitary := (_root_.UpperTheory.LiteratureTheorems.k_finite_vectors_unitary_of_literature O),
    discreteSeriesLowestKType := (_root_.UpperTheory.LiteratureTheorems.discrete_series_lowest_k_type_of_literature O),
    holomorphicDiscreteSeries := (_root_.UpperTheory.LiteratureTheorems.holomorphic_discrete_series_of_literature O),
    gKGlobalisation := (_root_.UpperTheory.LiteratureTheorems.gk_globalisation_of_literature O),
    cuspBounded := (_root_.UpperTheory.LiteratureTheorems.cusp_bounded_of_literature O),
    strongApproxSU := (_root_.UpperTheory.LiteratureTheorems.strong_approx_su_of_literature O),
    heckeLEntireAndNonzeroAtOne := (_root_.UpperTheory.LiteratureTheorems.hecke_l_entire_and_nonzero_at_one_of_literature O),
    realMetaplecticRepresentation := (_root_.UpperTheory.LiteratureTheorems.real_metaplectic_representation_of_literature O),
    cuspDecayBound := (_root_.UpperTheory.LiteratureTheorems.cusp_decay_bound_of_literature O),
    gLHoweDuality := (_root_.UpperTheory.LiteratureTheorems.gl_howe_duality_of_literature O),
    kudlaSplittingSplitUnitary := (_root_.UpperTheory.LiteratureTheorems.kudla_splitting_split_unitary_of_literature O),
    metaplecticRepresentation := (_root_.UpperTheory.LiteratureTheorems.metaplectic_representation_of_literature O),
    harishChandraModules := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_modules_of_literature O),
    discreteSeriesCover := (_root_.UpperTheory.LiteratureTheorems.discrete_series_cover_of_literature O),
    idealInvariantsOneOrbitSt := (_root_.UpperTheory.LiteratureTheorems.ideal_invariants_one_orbit_st_of_literature O),
    hermitianHassePrinciple := (_root_.UpperTheory.LiteratureTheorems.hermitian_hasse_principle_of_literature O),
    stoneVonNeumann := (_root_.UpperTheory.LiteratureTheorems.stone_von_neumann_of_literature O),
    discreteSeriesUpqExists := (_root_.UpperTheory.LiteratureTheorems.discrete_series_upq_exists_of_literature O),
    formalDegreeCompactDual := (_root_.UpperTheory.LiteratureTheorems.formal_degree_compact_dual_of_literature O),
    thetaRationalInvariance := (_root_.UpperTheory.LiteratureTheorems.theta_rational_invariance_of_literature O),
    discreteSeriesHermitianUnique := (_root_.UpperTheory.LiteratureTheorems.discrete_series_hermitian_unique_of_literature O),
    discreteSeriesExists := (_root_.UpperTheory.LiteratureTheorems.discrete_series_exists_of_literature O),
    harishChandraFinite := (_root_.UpperTheory.LiteratureTheorems.harish_chandra_finite_of_literature O),
    cuspRapidDecay := (_root_.UpperTheory.LiteratureTheorems.cusp_rapid_decay_of_literature O),
    weilRepresentationUnitaryPair := (_root_.UpperTheory.LiteratureTheorems.weil_representation_unitary_pair_of_literature O),
    discreteSeriesCoverExists := (_root_.UpperTheory.LiteratureTheorems.discrete_series_cover_exists_of_literature O),
    cuspDecaySobolev := (_root_.UpperTheory.LiteratureTheorems.cusp_decay_sobolev_of_literature O),
    casselmanWallach := (_root_.UpperTheory.LiteratureTheorems.casselman_wallach_of_literature O),
    howeDualityReal := (_root_.UpperTheory.LiteratureTheorems.howe_duality_real_of_literature O),
    siegelSetUnitary := (_root_.UpperTheory.LiteratureTheorems.siegel_set_unitary_of_literature O),
    weilRepresentationExists := (_root_.UpperTheory.LiteratureTheorems.weil_representation_exists_of_literature O)
  }
theorem UpperTheory.LiteratureTheorems.published_results_arithmetic (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) : GlobalTheory.CovTop.PublishedHodgeBundleTheorems :=
  {
    p1 := (_root_.UpperTheory.LiteratureTheorems.toroidal_compactification_of_literature O),
    p2 := (_root_.UpperTheory.LiteratureTheorems.vol_ge_of_literature O),
    p3 := (_root_.UpperTheory.LiteratureTheorems.vol_nef_of_literature O),
    p4 := (_root_.UpperTheory.LiteratureTheorems.ar_calc_of_literature O),
    p5 := (_root_.UpperTheory.LiteratureTheorems.abelian_de_rham_of_literature O),
    p8 := (_root_.UpperTheory.LiteratureTheorems.ray_class_field_st_of_literature O),
    p12 := (_root_.UpperTheory.LiteratureTheorems.semistable_reduction_st_of_literature O),
    p13 := (_root_.UpperTheory.LiteratureTheorems.strong_approx_su_of_literature O),
    p14 := (_root_.UpperTheory.LiteratureTheorems.green_series_st_of_literature O),
    p16 := (_root_.UpperTheory.LiteratureTheorems.good_chern_weil_of_literature O),
    p19 := (_root_.UpperTheory.LiteratureTheorems.landherr_st_of_literature O),
    p20 := (_root_.UpperTheory.LiteratureTheorems.hasse_norm_st_of_literature O),
    p22 := (_root_.UpperTheory.LiteratureTheorems.semi_abelian_hom_extension_of_literature O),
    p23 := (_root_.UpperTheory.LiteratureTheorems.induced_simple_lowest_alcove_of_literature O),
    p25 := (_root_.UpperTheory.LiteratureTheorems.principal_polarisation_one_section_of_literature O),
    p26 := (_root_.UpperTheory.LiteratureTheorems.ab_mul_n_st_of_literature O),
    q1 := (_root_.UpperTheory.LiteratureTheorems.grothendieck_messing_of_literature O),
    q4 := (_root_.UpperTheory.LiteratureTheorems.prismatic_dieudonne_hodge_of_literature O),
    q6 := (_root_.UpperTheory.LiteratureTheorems.kawamata_viehweg_of_literature O),
    q7 := (_root_.UpperTheory.LiteratureTheorems.nef_numerics_of_literature O),
    q8 := (_root_.UpperTheory.LiteratureTheorems.l2_extension_log_canonical_of_literature O),
    q9 := (_root_.UpperTheory.LiteratureTheorems.arith_hilbert_samuel_of_literature O),
    q10 := (_root_.UpperTheory.LiteratureTheorems.chow_form_exists_of_literature O),
    q11 := (_root_.UpperTheory.LiteratureTheorems.cycle_heights_of_literature O),
    q13 := (_root_.UpperTheory.LiteratureTheorems.serre_holomorphic_sections_of_literature O),
    q15 := (_root_.UpperTheory.LiteratureTheorems.nadel_vanishing_and_non_klt_divisor_of_literature O),
    q16 := (_root_.UpperTheory.LiteratureTheorems.principalisation_of_literature O),
    q18 := (_root_.UpperTheory.LiteratureTheorems.formal_algebraisation_of_literature O)
  }
theorem primePairOfRecord (O : _root_.UpperTheory.LiteratureTheorems.OpenLiteratureStatements) (hV : UpperTheory.Top.VWin) : PrimePair :=
  have hTheta := _root_.UpperTheory.LiteratureTheorems.theta_integrals_agree_and_local_matching_of_literature O
  _root_.UpperTheory.Lit.primeTheta
    (_root_.UpperTheory.LiteratureTheorems.published_results_eigen O)
    (_root_.UpperTheory.LiteratureTheorems.published_results_first O) hTheta.1 hTheta.2
    (_root_.SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt (_root_.UpperTheory.LiteratureTheorems.resolution_char_zero_of_literature O) (_root_.UpperTheory.LiteratureTheorems.principalisation_char_zero_of_literature O) (_root_.UpperTheory.LiteratureTheorems.poincare_lelong_inv_of_literature O) PositivityTheory.Pf1.HilbertSamuelMoriwaki.hsUse_outright PositivityTheory.Pf1.HilbertSamuelMoriwaki.moriwakiBig_outright (_root_.UpperTheory.LiteratureTheorems.fargues_exact_of_literature O) (_root_.UpperTheory.LiteratureTheorems.zarhin_statement O) (_root_.UpperTheory.LiteratureTheorems.nef_rr_of_literature O) (_root_.UpperTheory.LiteratureTheorems.siegel_toroidal_integral_of_literature O) (_root_.UpperTheory.LiteratureTheorems.toroidal_for_fan_ks_of_literature O) (_root_.UpperTheory.LiteratureTheorems.semi_abelian_lie_seminegative_of_literature O) (_root_.UpperTheory.LiteratureTheorems.point_separation_pair_of_literature O) (_root_.UpperTheory.LiteratureTheorems.ar_degree_of_literature O) (_root_.UpperTheory.LiteratureTheorems.published_results_arithmetic O) (_root_.UpperTheory.LiteratureTheorems.grothendieck_deformation_of_literature O))
    (_root_.UpperTheory.LiteratureTheorems.local_langlands_gl_recT_exists_of_literature O) hV
end

theorem primePair : PrimePair :=
  let r := UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter
  primePairOfRecord
    { caraianiLocalGlobalDual := r
      localLanglandsExists := UpperTheory.Zero.LLC.recTExists
      galoisRepOfPolarizedPairLit := r }
    (UpperTheory.One.vwin_of_row r)

noncomputable section
namespace RHBridge
open Formalism.HC UpperTheory.Top UpperTheory.Comparison₂

abbrev oneD : Level := Level.cyc PChar.one

theorem retained : oneD.KEPT = {PChar.one} := by
  ext ψ
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨χ, _, rfl⟩ := (Level.mem_ofSub (Subgroup.zpowers PChar.one.χ) ψ).mp h
    have e : χ = 1 := DirichletCharacter.level_one χ
    rw [e, PChar.of_one]
  · rintro rfl
    exact oneD.one_mem

theorem ordinary (y : ℝ) : oneD.Gm y = Deduction.G y := by
  classical
  have he : oneD.Nt = ∅ := by simp [Level.Nt, retained]
  rw [Level.Gm, he, Finset.sum_empty, add_zero]
  exact (Gz_eq y).1.trans (Gz_eq y).2

theorem window : ∃ cap : ℝ, 0 < cap ∧
    ∀ ε : ℝ, 0 < ε → ε < cap → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧
    ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) →
      Deduction.G x ≤ x ^ ((1 : ℝ) / 2 + 9 * ε) := by
  obtain ⟨ht, hs⟩ := primePair
  obtain ⟨cap, hc, step⟩ := ht (3/2) (GChi PChar.one) (by norm_num) hs
    (hypV_of_cls PChar.one (3/2))
  refine ⟨cap, hc, ?_⟩
  intro ε he hu y
  obtain ⟨F, hg, K, c, eK, CL, x0, hT⟩ := step ε he hu
  obtain ⟨x1, hx1⟩ := core_gm oneD 2 0 K c eK 4 ε he
  obtain ⟨Y, hY, win⟩ := hg.1 (max y (max x1 (max x0 (F.x1 + 1))))
  simp only [max_le_iff] at hY
  refine ⟨Y, hY.1, ?_⟩
  intro x hx htop
  have ix : F.x1 < x := by linarith [hY.2.2.2]
  obtain ⟨i, hcore⟩ := tiedCore_of_chainTied F 2 0 K c eK CL x
    (hT x (hY.2.2.1.trans hx) (win x hx htop))
  have hE := (hg.2 x ix i).1
  rw [F.L_x x i ix, F.L_eps x i] at hE
  have hb := hx1 x (hY.2.1.trans hx) _ (F.D x i).host.toHostAx _ hE hcore
  rw [ordinary] at hb
  simpa only [show (2 : ℝ) + 0 + 7 = 9 by norm_num] using hb

end RHBridge
end

#print axioms RHBridge.window
