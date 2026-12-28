import BtcLean.Impl.ISA.BlockImages.BtcdFlagsRV64
import BtcLean.Impl.ISA.BlockRules.JoinUnique
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.RulesAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ScriptHashClock
import BtcLean.Impl.ISA.RV64.Chain.Go.Signed
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # btcd's blockScriptFlags on RV64

  The function gives the rules for the scripts of a block. It takes them from the time, the
  version and the height of the node of the block and from the states of three deployments in the
  block before it. The word that it returns selects the rules of `BlockRules.blockFlags`.

  Checked claims:
  * `rule_flag`: the comparison of two heights decides a rule.
  * `flags_word`: the word that the function builds selects these rules.
  * `leads_btcdScriptFlags`: the function returns this word and no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Script (Flags)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- A flag of the word. -/
abbrev wordFlag (on : Prop) [Decidable on] (bit : Word) : Word := if on then bit else 0#64

/-- The function computes the word of these rules. -/
theorem flags_word {p2sh der check csv segwit tap : Prop} [Decidable p2sh] [Decidable der]
    [Decidable check] [Decidable csv] [Decidable segwit] [Decidable tap] :
    ((((((if p2sh then 1#64 else 0#64) ||| wordFlag der 0x40#64) ||| wordFlag check 0x8#64) |||
        wordFlag csv 0x10#64) ||| wordFlag segwit 0x1002#64) ||| wordFlag tap 0x10000#64) =
      (Spend.btcdFlagWord (joinFlags p2sh der check csv segwit tap)).zeroExtend 64 := by
  unfold joinFlags wordFlag
  by_cases a : p2sh <;> by_cases b : der <;> by_cases c : check <;> by_cases d : csv <;>
    by_cases e : segwit <;> by_cases f : tap <;>
    simp only [a, b, c, d, e, f, decide_true, decide_false, ite_true, ite_false] <;> decide

/-- The program compares two heights, then it negates the flag. -/
theorem rule_flag {version : Int} {h : BlockHeader} {height first : Nat}
    (enough : version ≤ h.signedVersion) :
    (if (if (height : Int) < first then 1#64 else 0#64 : Word).toNat < 1 then 1#64 else 0#64) =
      if RuleCounts version first h height then 1#64 else 0#64 := by
  by_cases lt : height < first
  · have one : (if (height : Int) < first then 1#64 else 0#64 : Word) = 1#64 :=
      ite_eq_left (by exact_mod_cast lt)
    rw [one, ite_eq_right (by decide), ite_eq_right fun both => absurd both.2 (by omega)]
  · have one : (if (height : Int) < first then 1#64 else 0#64 : Word) = 0#64 :=
      ite_eq_right (by exact_mod_cast lt)
    rw [one, ite_eq_left (by decide), ite_eq_left ⟨enough, by omega⟩]

private theorem low_byte (w : Word) : (w.setWidth 8).setWidth 64 = w &&& 255#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

variable {G : Program} {S : Given} {q : Nat → Word} {heap : Memory} {x w : Word}
  {post : State → Prop}

/-- The frame of the function. -/
private abbrev FlagFrame (G : Program) (x : Word) : Prop :=
  Owned G.p.readable G.p.writable 8 (x, 40)

set_option maxRecDepth 65536 in
/-- The flag for BIP66. -/
private theorem leads_der {der : Prop} [Decidable der]
    (code : Linked G.p BtcdFlagsRV64.image heap) (frame : FlagFrame G x) (top : q 2 = x)
    (one : q 5 = w) (flag : readLE heap (x + 36#64) 1 = if der then 1#64 else 0#64)
    (next : ∀ v, v 5 = w ||| wordFlag der 0x40#64 → Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2fc060#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc054#64, q, heap⟩ post := by
  unfold FlagFrame at frame
  by_cases on : der
  · rw [ite_eq_left on] at flag
    go_run 0x108
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_true]
  · rw [ite_eq_right on] at flag
    go_run 0x108
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_false, BitVec.or_zero]

set_option maxRecDepth 65536 in
/-- The flag for BIP65. -/
private theorem leads_check {check : Prop} [Decidable check]
    (code : Linked G.p BtcdFlagsRV64.image heap) (frame : FlagFrame G x) (top : q 2 = x)
    (one : q 5 = w) (flag : readLE heap (x + 37#64) 1 = if check then 1#64 else 0#64)
    (next : ∀ v, v 5 = w ||| wordFlag check 0x8#64 → Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2fc06c#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc060#64, q, heap⟩ post := by
  unfold FlagFrame at frame
  by_cases on : check
  · rw [ite_eq_left on] at flag
    go_run 0x114
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_true]
  · rw [ite_eq_right on] at flag
    go_run 0x114
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_false, BitVec.or_zero]

set_option maxRecDepth 65536 in
/-- The flag for BIP112. -/
private theorem leads_csv {csv : Prop} [Decidable csv]
    (code : Linked G.p BtcdFlagsRV64.image heap) (frame : FlagFrame G x) (top : q 2 = x)
    (one : q 5 = w) (flag : readLE heap (x + 38#64) 1 = 3#64 ↔ csv)
    (next : ∀ v, v 5 = w ||| wordFlag csv 0x10#64 ∧ v 7 = 3#64 → Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2fc07a#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc06c#64, q, heap⟩ post := by
  unfold FlagFrame at frame
  by_cases on : csv
  · have flag := flag.mpr on
    go_run 0x122
    refine next _ ⟨?_, ?_⟩ (by rv_keeps)
    · simp only [↓readPut, on, ite_true]
    · simp only [↓readPut]
  · have flag := mt flag.mp on
    go_run
    rw [ite_eq_right (Ne.symm flag)]
    refine next _ ⟨?_, ?_⟩ (by rv_keeps)
    · simp only [↓readPut, on, ite_false, BitVec.or_zero]
    · simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The flags for BIP141 and BIP147. -/
private theorem leads_segwit {segwit : Prop} [Decidable segwit]
    (code : Linked G.p BtcdFlagsRV64.image heap) (frame : FlagFrame G x) (top : q 2 = x)
    (one : q 5 = w) (three : q 7 = 3#64)
    (flag : readLE heap (x + 35#64) 1 = 3#64 ↔ segwit)
    (next : ∀ v, v 5 = w ||| wordFlag segwit 0x1002#64 ∧ v 7 = 3#64 →
      Keeps [1, 2, 10, 27] v q → Leads G.p G.lib ⟨0x2fc08a#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc07a#64, q, heap⟩ post := by
  unfold FlagFrame at frame
  by_cases on : segwit
  · have flag := flag.mpr on
    go_run 0x132
    refine next _ ⟨?_, ?_⟩ (by rv_keeps)
    · simp only [↓readPut, on, ite_true]
    · simp only [↓readPut]
  · have flag := mt flag.mp on
    go_run
    rw [ite_eq_right (Ne.symm flag)]
    refine next _ ⟨?_, ?_⟩ (by rv_keeps)
    · simp only [↓readPut, on, ite_false, BitVec.or_zero]
    · simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The flag for BIP341. -/
private theorem leads_tap {tap : Prop} [Decidable tap]
    (code : Linked G.p BtcdFlagsRV64.image heap) (one : q 5 = w) (three : q 7 = 3#64)
    (flag : q 10 &&& 255#64 = 3#64 ↔ tap)
    (next : ∀ v, v 5 = w ||| wordFlag tap 0x10000#64 → Keeps [1, 2, 27] v q →
      Leads G.p G.lib ⟨0x2fc098#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc08a#64, q, heap⟩ post := by
  by_cases on : tap
  · have flag := flag.mpr on
    go_run
    rw [ite_eq_left flag.symm]
    go_run 0x140
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_true]
  · have flag := mt flag.mp on
    go_run
    rw [ite_eq_right (Ne.symm flag)]
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_false, BitVec.or_zero]

set_option maxRecDepth 65536 in
/-- The end of the function builds the word from the six values and returns it. -/
private theorem leads_word {p2sh der check csv segwit tap : Prop} [Decidable p2sh] [Decidable der]
    [Decidable check] [Decidable csv] [Decidable segwit] [Decidable tap] {link : Word}
    (code : Linked G.p BtcdFlagsRV64.image heap) (frame : FlagFrame G x) (top : q 2 = x)
    (saved : readLE heap x 8 = link) (even : link.toNat % 2 = 0)
    (hashes : readLE heap (x + 39#64) 1 = if p2sh then 0#64 else 1#64)
    (der_ : readLE heap (x + 36#64) 1 = if der then 1#64 else 0#64)
    (check_ : readLE heap (x + 37#64) 1 = if check then 1#64 else 0#64)
    (csv_ : readLE heap (x + 38#64) 1 = 3#64 ↔ csv)
    (segwit_ : readLE heap (x + 35#64) 1 = 3#64 ↔ segwit)
    (tap_ : q 10 &&& 255#64 = 3#64 ↔ tap)
    (next : ∀ v, v 10 = (Spend.btcdFlagWord
        (joinFlags p2sh der check csv segwit tap)).zeroExtend 64 → v 11 = 0#64 → v 12 = 0#64 →
      v 2 = x + 40#64 → v 27 = q 27 → Leads G.p G.lib ⟨link, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fc04c#64, q, heap⟩ post := by
  unfold FlagFrame at frame
  have first : (if BitVec.toNat (if p2sh then 0#64 else 1#64 : Word) < 1 then 1#64 else 0#64) =
      if p2sh then 1#64 else 0#64 := by
    by_cases yes : p2sh <;> simp [yes]
  go_run 0xfc
  rw [first]
  refine leads_der code frame ?_ rfl der_ fun v₁ at₁ keep₁ => ?_
  · simp only [↓readPut]
  have to₁ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) := keep₁ j mem
  refine leads_check code frame ((to₁ 2 (by simp)).trans (by simp only [↓readPut])) at₁ check_
    fun v₂ at₂ keep₂ => ?_
  have to₂ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) := (keep₂ j mem).trans (to₁ j mem)
  refine leads_csv code frame ((to₂ 2 (by simp)).trans (by simp only [↓readPut])) at₂ csv_
    fun v₃ ⟨at₃, three₃⟩ keep₃ => ?_
  have to₃ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) := (keep₃ j mem).trans (to₂ j mem)
  refine leads_segwit code frame ((to₃ 2 (by simp)).trans (by simp only [↓readPut])) at₃
    three₃ segwit_ fun v₄ ⟨at₄, three₄⟩ keep₄ => ?_
  have to₄ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) := (keep₄ j mem).trans (to₃ j mem)
  have last : v₄ 10 &&& 255#64 = 3#64 ↔ tap := by
    rw [to₄ 10 (by simp)]
    simpa only [↓readPut] using tap_
  refine leads_tap code at₄ three₄ last fun v₅ at₅ keep₅ => ?_
  simp only [↓readPut] at at₅
  rw [flags_word] at at₅
  have to₅ (j : Nat) (mem : j ∈ [1, 2, 27]) : v₅ j = _ := (keep₅ j mem).trans (to₄ j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    omega))
  have at2 : v₅ 2 = x := (to₅ 2 (by simp)).trans (by simp only [↓readPut])
  have at27 : v₅ 27 = q 27 := (to₅ 27 (by simp)).trans (by simp only [↓readPut])
  go_run
  rw [even_target link even]
  refine next _ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The rule of BIP66 compares the version and the height. -/
private theorem leads_bip66 {h : BlockHeader} {height : Nat} {a n : Word} {P : ChainParams}
    (code : Linked G.p BtcdFlagsRV64.image heap) (still : Still S.I S.start heap)
    (field : Shown G.p.readable 8 (a + 48#64, 8)) (field' : Within S.I (a + 48#64, 8))
    (rules : RulesAt G S (S.data (a + 48#64)) P) (shown : Shown G.p.readable 8 (n, 120))
    (own : Within S.I (n, 112)) (at_ : readLE S.start (n + 56#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (version : (q 7).toInt = h.signedVersion) (at10 : q 10 = a)
    (at11 : q 11 = n)
    (next : ∀ v, v 7 = (if RuleCounts 3 P.scriptFlags.derSigHeight h height then 1#64 else 0#64) →
      v 6 = q 7 → Keeps [1, 2, 5, 10, 11, 27] v q →
      Leads G.p G.lib ⟨0x2fbfe6#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fbfc6#64, q, heap⟩ post := by
  have shown₁ := rules.shown
  have own₁ := rules.own
  have first := rules.bip66
  have small := rules.low66
  go_run
  rw [version]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · go_run 0x8e
    refine next _ ?_ ?_ (by rv_keeps)
    · simp only [↓readPut]
      exact (ite_eq_right (by omega)).symm
    · simp only [↓readPut]
  · go_run 0x8e
    refine next _ ?_ ?_ (by rv_keeps)
    · simp only [↓readPut]
      rw [signed_height low, toInt_small (by omega)]
      rw [signed_height small, toInt_small (by omega)]
      exact rule_flag (by omega)
    · simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The rule of BIP65 compares the version and the height. -/
private theorem leads_bip65 {h : BlockHeader} {height : Nat} {a n : Word} {P : ChainParams}
    (code : Linked G.p BtcdFlagsRV64.image heap) (still : Still S.I S.start heap)
    (field : Shown G.p.readable 8 (a + 48#64, 8)) (field' : Within S.I (a + 48#64, 8))
    (rules : RulesAt G S (S.data (a + 48#64)) P) (shown : Shown G.p.readable 8 (n, 120))
    (own : Within S.I (n, 112)) (at_ : readLE S.start (n + 56#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (version : (q 6).toInt = h.signedVersion) (at10 : q 10 = a)
    (at11 : q 11 = n)
    (next : ∀ v, v 6 = (if RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h height then 1#64
        else 0#64) → Keeps [1, 2, 5, 10, 11, 27] v q →
      Leads G.p G.lib ⟨0x2fc00c#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fbfee#64, q, heap⟩ post := by
  have shown₁ := rules.shown
  have own₁ := rules.own
  have first := rules.bip65
  have small := rules.low65
  go_run
  rw [version]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · go_run 0xb4
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut]
    exact (ite_eq_right (by omega)).symm
  · go_run 0xb4
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut]
    rw [signed_height low, toInt_small (by omega), signed_height small, toInt_small (by omega)]
    exact rule_flag (by omega)

set_option maxRecDepth 65536 in
/-- The function returns the rules for the scripts of the block with the header `h` behind the
headers `l`, and no error. -/
theorem leads_btcdScriptFlags {D : DeploymentView} {r : Nat → Word} {m : Memory}
    {ds : List (Word × Nat)} {h : BlockHeader} {l : List BlockHeader} {P : ChainParams}
    {known : List BlockHeader → Prop} {active : Word → List BlockHeader → Prop}
    [Decidable (active 2#64 l)] [Decidable (active 3#64 l)] [Decidable (active 4#64 l)]
    (code : Linked G.p BtcdFlagsRV64.image m)
    (states : DeploymentStates G S D (r 10) known active) (here : known l)
    (node : ChainAt G S (r 11) (h :: l))
    (field : Shown G.p.readable 8 (r 10 + 48#64, 8)) (field' : Within S.I (r 10 + 48#64, 8))
    (rules : RulesAt G S (S.data (r 10 + 48#64)) P) (clock : ScriptHashClock G S)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] ds (D.deep + 40) (3 * D.cost))
    (able : ∀ s ∈ ds, Able G S s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (holds : D.holds m ds) :
    Leads G.p G.lib ⟨btcdRV64FlagsBlockBase, r, m⟩
      (Returned G ⟨btcdRV64FlagsBlockBase, r, m⟩ ([(r 2 + 8#64, 16)] ++ ds) (3 * D.cost)
        fun q heap =>
          q 10 = (Spend.btcdFlagWord (blockFlags P (ScriptHashOn h) active h l)).zeroExtend 64 ∧
          q 11 = 0#64 ∧ q 12 = 0#64 ∧
            ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G m heap ds s) := by
  obtain ⟨node_, up, -, -⟩ := id node
  have own_ := node_.own
  have shown_ := node_.shown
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
  have pool := ready.pool (l := []) able (fun _ _ _ mem => (nomatch mem)) (n := 40) (by omega) rfl
  have ready' := ready.known (l := [])
  clear ready able
  go_start 40
  replace now := now.widen (hs := ds)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run 0x6e
  rw [clock_flag few (Iff.rfl : ScriptHashOn h ↔ _)]
  have old : (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat))).toInt =
      h.signedVersion := version_signed h
  refine leads_bip66 (a := r 10) (n := r 11) (height := l.length) (h := h) (P := P) code
    (now.stores (by region)).world.still field field' rules shown_ own_ height (by omega)
    (by simp only [↓readPut]; exact old)
    (by simp only [↓readPut]) (by simp only [↓readPut]) fun v₁ der_ ver_ keep₁ => ?_
  have to₁ (j : Nat) (mem : j ∈ [1, 2, 5, 10, 11, 27]) := keep₁ j mem
  have at2 : v₁ 2 = r 2 + 18446744073709551576#64 :=
    (to₁ 2 (by simp)).trans (by simp only [↓readPut])
  have at5 : v₁ 5 = if ScriptHashOn h then 0#64 else 1#64 :=
    (to₁ 5 (by simp)).trans (by simp only [↓readPut])
  have at10 : v₁ 10 = r 10 := (to₁ 10 (by simp)).trans (by simp only [↓readPut])
  have at11 : v₁ 11 = r 11 := (to₁ 11 (by simp)).trans (by simp only [↓readPut])
  have at27 : v₁ 27 = G.thread := (to₁ 27 (by simp)).trans (by simp only [↓readPut])
  simp only [↓readPut] at ver_
  go_run 0x96
  refine leads_bip65 (a := r 10) (n := r 11) (height := l.length) (h := h) (P := P) code
    (now.stores (by region)).world.still field field' rules shown_ own_ height (by omega)
    (by rw [ver_]; exact old) at10 at11 fun v₂ check_ keep₂ => ?_
  have to₂ (j : Nat) (mem : j ∈ [1, 2, 5, 10, 11, 27]) := keep₂ j mem
  have at2' : v₂ 2 = r 2 + 18446744073709551576#64 := (to₂ 2 (by simp)).trans at2
  have at5' : v₂ 5 = if ScriptHashOn h then 0#64 else 1#64 := (to₂ 5 (by simp)).trans at5
  have at10' : v₂ 10 = r 10 := (to₂ 10 (by simp)).trans at10
  have at11' : v₂ 11 = r 11 := (to₂ 11 (by simp)).trans at11
  have at27' : v₂ 27 = G.thread := (to₂ 27 (by simp)).trans at27
  go_run
  refine leads_askDeployment (ds := ds) (ks := []) (hl := l) states now pool .nil
    (fun _ _ _ mem => (nomatch mem)) holds ?_ ?_ here ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    go_next q₁ heap₁ ⟨-, -, ⟨ds₁, holds₁, pool, -, fresh₁⟩, error₁, on₁⟩
    go_run
    refine leads_askDeployment (ds := ds₁) (ks := []) (hl := l) states now pool .nil
      (fun _ _ _ mem => (nomatch mem)) holds₁ ?_ ?_ here ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
    case rest =>
      go_next q₂ heap₂ ⟨-, -, ⟨ds₂, holds₂, pool, -, fresh₂⟩, error₂, on₂⟩
      go_run
      refine leads_askDeployment (ds := ds₂) (ks := []) (hl := l) states now pool .nil
        (fun _ _ _ mem => (nomatch mem)) holds₂ ?_ ?_ here ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
      case rest =>
        go_next q₃ heap₃ ⟨-, -, ⟨ds₃, holds₃, pool, -, fresh₃⟩, error₃, on₃⟩
        have top₃ : q₃ 2 = r 2 + 18446744073709551576#64 := by assumption
        go_run 0xf4
        refine leads_word (x := r 2 + 18446744073709551576#64) (link := r 1)
          (p2sh := ScriptHashOn h) (der := RuleCounts 3 P.scriptFlags.derSigHeight h l.length)
          (check := RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h l.length)
          (csv := active 2#64 l) (segwit := active 3#64 l) (tap := active 4#64 l) code frame
          top₃ ?saved link ?hashes ?der ?check ?csv ?segwit on₃ fun v at10 at11 at12 at2 at27 => ?_
        case hashes | der | check =>
          simp only [readMemory]
          split <;> rfl
        case csv =>
          simp only [readMemory, BitVec.ushiftRight_zero, low_byte]
          exact on₁
        case segwit =>
          simp only [readMemory, BitVec.ushiftRight_zero, low_byte]
          exact on₂
        case saved => simp only [readMemory]
        rw [← even_target (r 1) link]
        refine Now.back now (by region) link rfl ?top ?thread fun _ => ?_
        case top => rw [at2, BitVec.add_assoc]; exact BitVec.add_zero _
        case thread => rw [at27, thread]; assumption
        refine ⟨at10, at11, at12, ds₃, holds₃, fun s mem => Fresh.trace (fresh₃ s mem) fun o one =>
          Fresh.trace (fresh₂ o one) fresh₁⟩
      case refine_2 =>
        simp only [↓readPut]
        exact up
      case refine_3 =>
        simp only [↓readPut]
        decide
      all_goals go_side
    case refine_2 =>
      simp only [↓readPut]
      exact up
    case refine_3 =>
      simp only [↓readPut]
      decide
    all_goals go_side
  case refine_2 =>
    simp only [↓readPut]
    exact up
  case refine_3 =>
    simp only [↓readPut]
    decide
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
