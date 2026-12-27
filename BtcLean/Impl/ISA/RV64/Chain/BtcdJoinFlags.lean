import BtcLean.Impl.ISA.BlockRules.JoinRules
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.JoinRules
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The script flags in btcd's checkConnectBlock on RV64

  Checked claims:
  * `joinFlags_word`: the word that the function builds has these flags.
  * `leads_joinFlags`: the function computes the word of the script flags.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open Wide Go BlockRules

variable {G : Program} {q : Nat → Word} {heap : Memory} {x w : Word} {post : State → Prop}
  {der check csv segwit tap : Prop} [Decidable der] [Decidable check] [Decidable csv]
  [Decidable segwit] [Decidable tap]

/-- A flag of the word. -/
abbrev flagBit (on : Prop) [Decidable on] (bit : Word) : Word := if on then bit else 0#64

set_option maxRecDepth 65536 in
/-- The flag for BIP66. -/
theorem leads_flagDer (connect : Linked G.p BtcdConnectRV64.image heap)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551368#64, 248))
    (top : q 2 = x + 18446744073709551368#64)
    (one : readLE heap (x + 18446744073709551420#64) 1 = w)
    (flag : readLE heap (x + 18446744073709551421#64) 1 = if der then 1#64 else 0#64)
    (next : ∀ v, v 13 = w ||| flagBit der 0x40#64 → Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2f6b56#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6b3c#64, q, heap⟩ post := by
  by_cases on : der
  · rw [ite_eq_left on] at flag
    go_run 0x61e
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_true]
  · rw [ite_eq_right on] at flag
    go_run 0x61e
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_false, BitVec.or_zero]

set_option maxRecDepth 65536 in
/-- The flag for BIP65. -/
theorem leads_flagCheck (connect : Linked G.p BtcdConnectRV64.image heap)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551368#64, 248))
    (top : q 2 = x + 18446744073709551368#64)
    (one : q 13 = w)
    (flag : readLE heap (x + 18446744073709551422#64) 1 = if check then 1#64 else 0#64)
    (next : ∀ v, v 13 = w ||| flagBit check 0x8#64 → Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2f6b62#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6b56#64, q, heap⟩ post := by
  by_cases on : check
  · rw [ite_eq_left on] at flag
    go_run 0x62a
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_true]
  · rw [ite_eq_right on] at flag
    go_run 0x62a
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_false, BitVec.or_zero]

set_option maxRecDepth 65536 in
/-- The flag for BIP112. -/
theorem leads_flagCsv (connect : Linked G.p BtcdConnectRV64.image heap)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551368#64, 248))
    (top : q 2 = x + 18446744073709551368#64)
    (one : q 13 = w)
    (flag : readLE heap (x + 18446744073709551488#64) 8 = 3#64 ↔ csv)
    (next : ∀ v, v 13 = w ||| flagBit csv 0x10#64 ∧ v 6 = 3#64 → Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2f6b6e#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6b62#64, q, heap⟩ post := by
  by_cases on : csv
  · have flag := flag.mpr on
    go_run 0x636
    refine next _ ⟨?_, ?_⟩ (by rv_keeps)
    · simp only [↓readPut, on, ite_true]
    · simp only [↓readPut]
  · have flag := mt flag.mp on
    go_run
    rw [ite_eq_right flag]
    refine next _ ⟨?_, ?_⟩ (by rv_keeps)
    · simp only [↓readPut, on, ite_false, BitVec.or_zero]
    · simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The flags for BIP141 and BIP147. -/
theorem leads_flagSegwit (connect : Linked G.p BtcdConnectRV64.image heap)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551368#64, 248))
    (top : q 2 = x + 18446744073709551368#64)
    (one : q 13 = w) (three : q 6 = 3#64)
    (flag : readLE heap (x + 18446744073709551504#64) 8 = 3#64 ↔ segwit)
    (next : ∀ v, v 13 = w ||| flagBit segwit 0x1002#64 ∧ v 6 = 3#64 →
      Keeps [1, 2, 10, 27] v q →
      Leads G.p G.lib ⟨0x2f6b7c#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6b6e#64, q, heap⟩ post := by
  by_cases on : segwit
  · have flag := flag.mpr on
    go_run 0x644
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
theorem leads_flagTap (connect : Linked G.p BtcdConnectRV64.image heap)
    (one : q 13 = w) (three : q 6 = 3#64) (flag : q 10 &&& 255#64 = 3#64 ↔ tap)
    (next : ∀ v, v 13 = w ||| flagBit tap 0x10000#64 → Keeps [1, 2, 27] v q →
      Leads G.p G.lib ⟨0x2f6b8a#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6b7c#64, q, heap⟩ post := by
  by_cases on : tap
  · have flag := flag.mpr on
    go_run
    rw [ite_eq_left flag]
    go_run 0x652
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_true]
  · have flag := mt flag.mp on
    go_run
    rw [ite_eq_right flag]
    refine next _ ?_ (by rv_keeps)
    simp only [↓readPut, on, ite_false, BitVec.or_zero]

/-- The function computes the word of these rules. -/
theorem joinFlags_word {p2sh : Prop} [Decidable p2sh] :
    ((((((if p2sh then 1#64 else 0#64) ||| flagBit der 0x40#64) ||| flagBit check 0x8#64) |||
        flagBit csv 0x10#64) ||| flagBit segwit 0x1002#64) ||| flagBit tap 0x10000#64) =
      (Spend.btcdFlagWord (joinFlags p2sh der check csv segwit tap)).zeroExtend 64 := by
  unfold joinFlags flagBit
  by_cases a : p2sh <;> by_cases b : der <;> by_cases c : check <;> by_cases d : csv <;>
    by_cases e : segwit <;> by_cases f : tap <;>
    simp only [a, b, c, d, e, f, decide_true, decide_false, ite_true, ite_false] <;> decide

/-- The function computes the word of the script flags. -/
theorem leads_joinFlags {p2sh : Prop} [Decidable p2sh]
    (connect : Linked G.p BtcdConnectRV64.image heap)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551368#64, 248))
    (top : q 2 = x + 18446744073709551368#64)
    (hashes : readLE heap (x + 18446744073709551420#64) 1 = if p2sh then 1#64 else 0#64)
    (der_ : readLE heap (x + 18446744073709551421#64) 1 = if der then 1#64 else 0#64)
    (check_ : readLE heap (x + 18446744073709551422#64) 1 = if check then 1#64 else 0#64)
    (csv_ : readLE heap (x + 18446744073709551488#64) 8 = 3#64 ↔ csv)
    (segwit_ : readLE heap (x + 18446744073709551504#64) 8 = 3#64 ↔ segwit)
    (tap_ : q 10 &&& 255#64 = 3#64 ↔ tap)
    (next : ∀ v, v 13 = (Spend.btcdFlagWord
        (joinFlags p2sh der check csv segwit tap)).zeroExtend 64 →
      Keeps [1, 2, 27] v q → Leads G.p G.lib ⟨0x2f6b8a#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f6b3c#64, q, heap⟩ post := by
  refine leads_flagDer connect frame top hashes der_ fun v₁ at₁ keep₁ => ?_
  refine leads_flagCheck connect frame ((keep₁ 2 (by simp)).trans top) at₁ check_
    fun v₂ at₂ keep₂ => ?_
  have to₂ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) : v₂ j = q j :=
    (keep₂ j mem).trans (keep₁ j mem)
  refine leads_flagCsv connect frame ((to₂ 2 (by simp)).trans top) at₂ csv_
    fun v₃ ⟨at₃, three₃⟩ keep₃ => ?_
  have to₃ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) : v₃ j = q j := (keep₃ j mem).trans (to₂ j mem)
  refine leads_flagSegwit connect frame ((to₃ 2 (by simp)).trans top) at₃ three₃ segwit_
    fun v₄ ⟨at₄, three₄⟩ keep₄ => ?_
  have to₄ (j : Nat) (mem : j ∈ [1, 2, 10, 27]) : v₄ j = q j := (keep₄ j mem).trans (to₃ j mem)
  refine leads_flagTap connect at₄ three₄ (to₄ 10 (by simp) ▸ tap_) fun v₅ at₅ keep₅ => ?_
  rw [joinFlags_word] at at₅
  refine next v₅ at₅ fun j mem => (keep₅ j mem).trans (to₄ j ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  omega

end BtcLean.Impl.ISA.RV64.Chain
