import BtcLean.Impl.ISA.BlockImages.BtcdFlagsAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdScriptFlags
import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.X86.Chain.Go.RulesAt
import BtcLean.Impl.ISA.X86.Chain.Go.ScriptHashClock

/-!
  # btcd's blockScriptFlags on x86-64

  The function gives the rules for the scripts of a block. It takes them from the time, the
  version and the height of the node of the block and from the states of three deployments in the
  block before it.

  Checked claims:
  * `leads_btcdScriptFlags`: the function returns the word of `BlockRules.blockFlags` and no
    error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able ChainAt Fresh Given version_signed signed_height)
open BtcLean.Impl.ISA.RV64.Chain (flags_word rule_flag)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {q : Nat → Word} {heap : Memory} {a n fs : Word}
  {f : Flags} {post : State → Prop} {h : BlockHeader} {height : Nat} {P : ChainParams}

set_option maxRecDepth 65536 in
/-- The rule of BIP66 compares the version and the height. -/
private theorem leads_der (code : Linked G.p BtcdFlagsAMD64.image heap)
    (still : Still S.I S.start heap)
    (field : Shown (reads G.p) 8 (a + 48#64, 8)) (field' : Within S.I (a + 48#64, 8))
    (rules : RulesAt G S (S.data (a + 48#64)) P) (shown : Shown (reads G.p) 8 (n, 120))
    (own : Within S.I (n, 112)) (at_ : readLE S.start (n + 56#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (at0 : q 0 = a) (at3 : q 3 = n)
    (next : ∀ v g', (v 8).setWidth 8 =
        (if RuleCounts 3 P.scriptFlags.derSigHeight h height then 1#8 else 0#8) →
      Keeps [0, 1, 2, 3, 4, 5, 6, 7, 14, 46, 47, 48] v q →
      Leads G.p G.lib ⟨0x7cc730#64, v, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨if h.signedVersion < 3 then 0x7cc72d#64 else 0x7cc718#64,
      q, f, heap, fs⟩ post := by
  have shown₁ := rules.shown
  have own₁ := rules.own
  have first := rules.bip66
  have small := rules.low66
  refine leads_branch (fun yes => ?_) fun no => ?_
  · xgo_run 112
    refine next _ _ ?_ (by x_keeps)
    have none : ¬RuleCounts 3 P.scriptFlags.derSigHeight h height :=
      fun both => absurd both.1 (by omega)
    rw [ite_eq_right none]
    simp only [↓readPut]
    rfl
  · xgo_run 112
    refine next _ _ ?_ (by x_keeps)
    have count : RuleCounts 3 P.scriptFlags.derSigHeight h height ↔
        P.scriptFlags.derSigHeight ≤ height := and_iff_right (by omega)
    simp only [↓readPut, blend_read_8, narrow_ofNat]
    rw [toInt_small32 small, toInt_small32 low]
    simp only [count, Nat.cast_le]

set_option maxRecDepth 65536 in
/-- The function stores the first rule and the two times, and it makes the comparison for
BIP65. -/
private theorem leads_check (code : Linked G.p BtcdFlagsAMD64.image heap)
    (field : Shown (reads G.p) 8 (a + 48#64, 8)) (field' : Within S.I (a + 48#64, 8))
    (rules : RulesAt G S (S.data (a + 48#64)) P) (shown : Shown (reads G.p) 8 (n, 120))
    (own : Within S.I (n, 112)) (at_ : readLE S.start (n + 56#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (at0 : q 0 = a) (at3 : q 3 = n)
    (frame : Owned (reads G.p) (writes G.p) 8 (q 4, 48))
    (still' : Still S.I S.start (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      heap
      (q 4 + 40#64) (q 7)) (q 4 + 32#64) (q 2)) (q 4 + 29#64) (BitVec.setWidth 64
      (BitVec.setWidth 8 (q 8)))))
    (next : ∀ v g', (v 6).setWidth 8 =
        (if RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h height then 1#8 else 0#8) →
      Keeps [0, 1, 2, 3, 4, 5, 7, 8, 14, 46, 47, 48] v q →
      Linked G.p BtcdFlagsAMD64.image (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8
        (Btcd.RiscV.storeLE 8 heap (q 4 + 40#64) (q 7)) (q 4 + 32#64) (q 2)) (q 4 + 29#64)
        (BitVec.setWidth 64 (BitVec.setWidth 8 (q 8)))) →
      Leads G.p G.lib ⟨0x7cc75b#64, v, g',
        Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (q 4 + 40#64) (q 7))
          (q 4 + 32#64) (q 2)) (q 4 + 29#64) (BitVec.setWidth 64
          (BitVec.setWidth 8 (q 8))), fs⟩ post)
    (version : (BitVec.setWidth 32 (q 6)).toInt = h.signedVersion) :
    Leads G.p G.lib ⟨0x7cc730#64, q, f, heap, fs⟩ post := by
  have shown₁ := rules.shown
  have own₁ := rules.own
  have first := rules.bip65
  have small := rules.low65
  have read : readLE (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
      (q 4 + 40#64) (q 7)) (q 4 + 32#64) (q 2)) (q 4 + 29#64) (BitVec.setWidth 64
      (BitVec.setWidth 8 (q 8)))) (a + 48#64) 8 = S.data (a + 48#64) :=
    read_still still' field' .refl
  xgo_run 134
  rw [version]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · xgo_run 155
    refine next _ _ ?_ (by x_keeps) (by assumption)
    have none : ¬RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h height :=
      fun both => absurd both.1 (by omega)
    rw [ite_eq_right none]
    simp only [↓readPut]
    rfl
  · xgo_run 140
    simp only [read]
    xgo_run 155
    have one := (read_still still' own (by region)).trans at_
    have two := (read_still (a := S.data (a + 48#64) + 136#64) (n := 4) still' own₁
      (by region)).trans first
    refine next _ _ ?_ (by x_keeps) (by assumption)
    have count : RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h height ↔
        P.scriptFlags.checkLockTimeVerifyHeight ≤ height := and_iff_right (by omega)
    simp only [↓readPut, blend_read_8, one, two, narrow_ofNat]
    rw [toInt_small32 small, toInt_small32 low]
    simp only [count, Nat.cast_le]

set_option maxRecDepth 65536 in
/-- The function returns the rules for the scripts of the block with the header `h` behind the
headers `l`, and no error. -/
theorem leads_btcdScriptFlags {D : DeploymentView} {r : Nat → Word} {m : Memory}
    {g : Flags} {fs : Word} {ds : List (Word × Nat)} {h : BlockHeader} {l : List BlockHeader}
    {P : ChainParams} {active : Word → List BlockHeader → Prop}
    [Decidable (active 2#64 l)] [Decidable (active 3#64 l)] [Decidable (active 4#64 l)]
    (code : Linked G.p BtcdFlagsAMD64.image m)
    (states : DeploymentStates G S D (r 0) active)
    (node : ChainAt G.base S (r 3) (h :: l))
    (field : Shown (reads G.p) 8 (r 0 + 48#64, 8)) (field' : Within S.I (r 0 + 48#64, 8))
    (rules : RulesAt G S (S.data (r 0 + 48#64)) P) (clock : ScriptHashClock G S)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] ds (D.deep + 64) (3 * D.cost))
    (able : ∀ s ∈ ds, Able G.base S s) (apart : ∀ s ∈ ds, Away s [(r 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)) (holds : D.holds m ds) :
    Leads G.p G.lib ⟨btcdAMD64FlagsBlockBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64FlagsBlockBase, r, g, m, fs⟩ ([(r 4 + 8#64, 16)] ++ ds) (3 * D.cost)
        fun q heap =>
          q 0 = (Spend.btcdFlagWord (blockFlags P (ScriptHashOn h) active h l)).zeroExtend 64 ∧
          q 3 = 0#64 ∧ q 1 = 0#64 ∧
            ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G.base m heap ds s) := by
  obtain ⟨node_, up, -, -⟩ := id node
  have own_ := node_.own
  have shown_ : Shown (reads G.p) 8 (r 3, 120) := node_.shown
  have time := node_.time
  have version := node_.version
  have height := node_.height
  have few := h.time.toNat_lt
  have low := node_.low
  have clock_ := clock.shown
  have clockOwn := clock.own
  have wall := clock.wall
  have ext := clock.seconds
  have shown₁ := rules.shown
  have own₁ := rules.own
  have bip65 := rules.bip65
  have bip66 := rules.bip66
  have pool := ready.pool (l := []) able apart (n := 64) (by omega) rfl
  have ready' := ready.known (l := [])
  clear ready able apart
  xgo_start 56
  replace now := now.widen (hs := ds)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have old : (BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat)).toInt = h.signedVersion := by
    have same : BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat) = h.version.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      have := h.version.toNat_lt
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
      omega
    rw [same]
    rfl
  xgo_run
  rw [old]
  have still₁ := (now.stores (m' := Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 5))
    (by region)).world.still
  refine leads_der (a := r 0) (n := r 3) (h := h) (height := l.length) (P := P) code still₁ field
    field' rules shown_ own_ height (by omega) ?c0 ?c3 fun v₁ g₁ der_ keep₁ => ?next
  case c0 => simp only [↓readPut]
  case c3 => simp only [↓readPut]
  have to₁ (j : Nat) (mem : j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 14, 46, 47, 48]) := keep₁ j mem
  have at0 : v₁ 0 = r 0 := (to₁ 0 (by simp)).trans (by simp only [↓readPut])
  have at2 : v₁ 2 = 1333238400#64 := (to₁ 2 (by simp)).trans (by simp only [↓readPut])
  have at3 : v₁ 3 = r 3 := (to₁ 3 (by simp)).trans (by simp only [↓readPut])
  have at4 : v₁ 4 = r 4 + 18446744073709551560#64 :=
    (to₁ 4 (by simp)).trans (by simp only [↓readPut])
  have at6 : (BitVec.setWidth 32 (v₁ 6)).toInt = h.signedVersion := by
    rw [to₁ 6 (by simp)]
    simp only [↓readPut, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
      Nat.reduceLeDiff]
    exact old
  have at7 : v₁ 7 = BitVec.ofNat 64 h.time.toNat :=
    (to₁ 7 (by simp)).trans (by simp only [↓readPut])
  have still₂ := (now.stores (m' := Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
    (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) (v₁ 4 + 40#64) (v₁ 7))
    (v₁ 4 + 32#64) (v₁ 2)) (v₁ 4 + 29#64) (BitVec.setWidth 64 (BitVec.setWidth 8 (v₁ 8))))
    (by rw [at4]; region)).world.still
  have code₁ : Linked G.p BtcdFlagsAMD64.image
      (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) := code
  refine leads_check (a := r 0) (n := r 3) (h := h) (height := l.length) (P := P) code₁
    field field' rules shown_ own_ height (by omega) at0 at3 (by rw [at4]; region) still₂
    (fun v₂ g₂ check_ keep₂ code₂ => ?_) at6
  have to₂ (j : Nat) (mem : j ∈ [0, 1, 2, 3, 4, 5, 7, 8, 14, 46, 47, 48]) := keep₂ j mem
  have bt0 : v₂ 0 = r 0 := (to₂ 0 (by simp)).trans at0
  have bt3 : v₂ 3 = r 3 := (to₂ 3 (by simp)).trans at3
  have bt4 : v₂ 4 = r 4 + 18446744073709551560#64 := (to₂ 4 (by simp)).trans at4
  rw [at2, at4, at7] at still₂ code₂ ⊢
  simp only [BitVec.add_assoc, addLiterals] at still₂ code₂ ⊢
  xgo_run
  refine leads_askDeployment (ds := ds) (ks := []) (hl := l) states now pool .nil
    (fun _ _ _ mem => (nomatch mem)) holds ?at0' ?node' ?id' ?stores' ?link' ?high' ?clear' ?fwd'
    ?z1 ?z2 ?top' ?thread' ?deep' ?sub' ?use' ?inner' ?cheap' ?spill' ?rest
  case node' =>
    simp only [↓readPut]
    exact up
  case id' =>
    simp only [↓readPut]
    decide
  case fwd' =>
    have at48 : v₂ 48 = r 48 := (to₂ 48 (by simp)).trans ((to₁ 48 (by simp)).trans
      (by simp only [↓readPut]))
    simp only [Forward, ↓readPut]
    rw [at48] at *
    exact forward
  case rest =>
    xgo_next q₁ heap₁ ⟨-, -, ⟨ds₁, holds₁, pool, -, fresh₁⟩, error₁, on₁⟩
    have hchain : readLE heap₁ (r 4 + 8#64) 8 = r 0 := by
      rw [read_spares spares (r := (r 4 + 8#64, 16)) (by region) (by simp) (by region)]
      simp only [readMemory]
    have hnode : readLE heap₁ (r 4 + 16#64) 8 = r 3 := by
      rw [read_spares spares (r := (r 4 + 8#64, 16)) (by region) (by simp) (by region)]
      simp only [readMemory]
    have hder : readLE heap₁ (r 4 + 18446744073709551589#64) 1 =
        if RuleCounts 3 P.scriptFlags.derSigHeight h l.length then 1#64 else 0#64 := by
      rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
        (by region)]
      simp only [readMemory, der_]
      split <;> rfl
    have hcheck : readLE heap₁ (r 4 + 18446744073709551590#64) 1 =
        if RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h l.length then 1#64
        else 0#64 := by
      rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
        (by region)]
      simp only [readMemory, check_]
      split <;> rfl
    have hactive : readLE heap₁ (r 4 + 18446744073709551592#64) 8 = 1333238400#64 := by
      rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
        (by region)]
      simp only [readMemory]
    have htime : readLE heap₁ (r 4 + 18446744073709551600#64) 8 =
        BitVec.ofNat 64 h.time.toNat := by
      rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
        (by region)]
      simp only [readMemory]
    xgo_run
    refine leads_askDeployment (ds := ds₁) (ks := []) (hl := l) states now pool .nil
      (fun _ _ _ mem => (nomatch mem)) holds₁ ?at0'' ?node'' ?id'' ?stores'' ?link'' ?high''
      ?clear'' ?fwd'' ?z1' ?z2' ?top'' ?thread'' ?deep'' ?sub'' ?use'' ?inner'' ?cheap'' ?spill''
      ?rest'
    case node'' =>
      simp only [↓readPut]
      exact up
    case id'' =>
      simp only [↓readPut]
      decide
    case rest' =>
      xgo_next q₂ heap₂ ⟨-, -, ⟨ds₂, holds₂, pool, -, fresh₂⟩, error₂, on₂⟩
      have hchain₂ : readLE heap₂ (r 4 + 8#64) 8 = r 0 := by
        rw [read_spares spares (r := (r 4 + 8#64, 16)) (by region) (by simp) (by region)]
        simp only [readMemory]
      have hnode₂ : readLE heap₂ (r 4 + 16#64) 8 = r 3 := by
        rw [read_spares spares (r := (r 4 + 8#64, 16)) (by region) (by simp) (by region)]
        simp only [readMemory]
      have hder₂ : readLE heap₂ (r 4 + 18446744073709551589#64) 1 =
          if RuleCounts 3 P.scriptFlags.derSigHeight h l.length then 1#64 else 0#64 := by
        rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
          (by region)]
        simp only [readMemory, der_]
        split <;> rfl
      have hcheck₂ : readLE heap₂ (r 4 + 18446744073709551590#64) 1 =
          if RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h l.length then 1#64
          else 0#64 := by
        rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
          (by region)]
        simp only [readMemory, check_]
        split <;> rfl
      have hactive₂ : readLE heap₂ (r 4 + 18446744073709551592#64) 8 = 1333238400#64 := by
        rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
          (by region)]
        simp only [readMemory]
      have htime₂ : readLE heap₂ (r 4 + 18446744073709551600#64) 8 =
          BitVec.ofNat 64 h.time.toNat := by
        rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
          (by region)]
        simp only [readMemory]
      have hcsv : readLE heap₂ (r 4 + 18446744073709551591#64) 1 =
          BitVec.setWidth 64 (BitVec.setWidth 8 (q₁ 0)) := by
        rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
          (by region)]
        simp only [readMemory, BitVec.ushiftRight_zero]
        simp [BitVec.setWidth_setWidth_of_le]
      xgo_run
      refine leads_askDeployment (ds := ds₂) (ks := []) (hl := l) states now pool .nil
        (fun _ _ _ mem => (nomatch mem)) holds₂ ?at3' ?node3 ?id3 ?stores3 ?link3 ?high3
        ?clear3 ?fwd3 ?z13 ?z23 ?top3 ?thread3 ?deep3 ?sub3 ?use3 ?inner3 ?cheap3 ?spill3 ?rest3
      case node3 =>
        simp only [↓readPut]
        exact up
      case id3 =>
        simp only [↓readPut]
        decide
      case rest3 =>
        xgo_next q₃ heap₃ ⟨-, -, ⟨ds₃, holds₃, pool, -, fresh₃⟩, error₃, on₃⟩
        have hder₃ : readLE heap₃ (r 4 + 18446744073709551589#64) 1 =
            if RuleCounts 3 P.scriptFlags.derSigHeight h l.length then 1#64 else 0#64 := by
          rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
            (by region)]
          simp only [readMemory, der_]
          split <;> rfl
        have hcheck₃ : readLE heap₃ (r 4 + 18446744073709551590#64) 1 =
            if RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h l.length then 1#64
            else 0#64 := by
          rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
            (by region)]
          simp only [readMemory, check_]
          split <;> rfl
        have hactive₃ : readLE heap₃ (r 4 + 18446744073709551592#64) 8 = 1333238400#64 := by
          rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
            (by region)]
          simp only [readMemory]
        have htime₃ : readLE heap₃ (r 4 + 18446744073709551600#64) 8 =
            BitVec.ofNat 64 h.time.toNat := by
          rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
            (by region)]
          simp only [readMemory]
        have hcsv₃ : readLE heap₃ (r 4 + 18446744073709551591#64) 1 =
            BitVec.setWidth 64 (BitVec.setWidth 8 (q₁ 0)) := by
          rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
            (by region)]
          simp only [readMemory, BitVec.ushiftRight_zero]
          simp [BitVec.setWidth_setWidth_of_le]
        have hseg₃ : readLE heap₃ (r 4 + 18446744073709551588#64) 1 =
            BitVec.setWidth 64 (BitVec.setWidth 8 (q₂ 0)) := by
          rw [read_spares spares (r := (r 4 + 18446744073709551552#64, 64)) (by region) (by simp)
            (by region)]
          simp only [readMemory, BitVec.ushiftRight_zero]
          simp [BitVec.setWidth_setWidth_of_le]
        xgo_run
        xgo_return
        refine ⟨?_, trivial, trivial, ds₃, holds₃, fun s mem =>
          Fresh.trace (fresh₃ s mem) fun o one => Fresh.trace (fresh₂ o one) fresh₁⟩
        have since : 1333238400 ≤ (BitVec.ofNat 64 h.time.toNat).toInt ↔ ScriptHashOn h := by
          rw [toInt_small (by omega)]
          unfold ScriptHashOn scriptHashTime
          omega
        unfold blockFlags
        rw [← flags_word]
        unfold RV64.Chain.wordFlag
        simp only [since, der_, check_, on₁, on₂, on₃]
        by_cases a : ScriptHashOn h <;>
          by_cases b : RuleCounts 3 P.scriptFlags.derSigHeight h l.length <;>
          by_cases c : RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h l.length <;>
          by_cases d : active 2#64 l <;> by_cases e : active 3#64 l <;>
          by_cases f : active 4#64 l <;>
          simp [a, b, c, d, e, f] <;> split_ifs <;> rfl
      all_goals xgo_side
    all_goals xgo_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
