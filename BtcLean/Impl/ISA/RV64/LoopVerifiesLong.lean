import BtcLean.Impl.ISA.RV64.LoopStowed
import BtcLean.Impl.ISA.RV64.LoopTapCrowded

/-!
  # Step calls verifyWitnessProgram for any number of items on RV64

  Checked claims:
  * The function returns an error if the version-zero program starts no script on this witness.
    Else it returns nil, and the engine is ready for the witness script. The table of the main stack
    may be another one if the script starts with more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessStart (Ask hashSite)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {program : List UInt8} {items : List Item} {r : Nat → Word}
  {i n k room cap cost e depth fee turn copy d rate : Nat}

/-- What the call takes from the heap at most for a witness with `n` items. -/
def longVerifyPrice (H : GoHeap) (turn copy rate n : Nat) : Nat :=
  verifyPrice H turn copy + (4 * n + 1) * rate

/-- The engine is ready for a witness script with more than 1,000 items. -/
def Overfull (j : Job) (w : Turn) (back link : Word) (program : List UInt8) (items : List Item)
    (cap cost : Nat) (m heap : Memory) : Prop :=
  ∃ J arr text size script rest main rows, 1000 < rest.length ∧ rest.length ≤ items.length ∧
    Starts program (items.map Item.bytes).reverse script (rest.map Item.bytes) ∧
    Stowed j w back link cap cost J arr text size script rest main rows m heap

/-- The call of verifyWitnessProgram. -/
theorem Passing.verifies_any
    (h : Passing j w back link j.pl.count (turnWords j.pl) cost m heap) (S : Spare j w cap m)
    (listed : ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x)
    (N : VerifyNeeds j lib e depth fee turn copy) (F : Freed j w)
    (L : CrossNeeds j lib e depth fee d rate)
    (V : WitnessHeld j.p j.pl.vm i prog program wit items room w.I heap)
    (W : Witnessed j.p (headless j.pl.vm w.I) heap wit items) (thin : items.length < 2 ^ 28)
    (P : Programs j.pl.vm prog program.length m) (version : readLE heap (j.pl.vm + 80) 2 = 0)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (few : k ≤ 1000) (top : 48 ≤ w.a.top)
    (rich : longVerifyPrice j.H turn copy rate items.length ≤ j.H.room heap)
    (ret : r 1 = btcdRV64EngineStepBase + word 768) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (args : r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word items.length ∧
      r 13 = word room) :
    Served j.p lib (fun t => t.pc = btcdRV64EngineStepBase + word 768 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧
      ((t.regs 10 ≠ 0 ∧
        (∀ script stack, ¬Starts program (items.map Item.bytes).reverse script stack) ∧
        GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) ::
          (spareRows j.pl cap ++ (j.pl.vm + 288, 24) :: lateWords j.pl))
          (longVerifyPrice j.H turn copy rate items.length) heap t.mem) ∨
      (t.regs 10 = 0 ∧ ((∃ J arr text size script rest,
          Starts program (items.map Item.bytes).reverse script (rest.map Item.bytes) ∧
          Verified j w back link j.pl.count cap (cost + verifyPrice j.H turn copy) J arr text size
            script rest m t.mem) ∨
        Overfull j w back link program items cap
          (cost + longVerifyPrice j.H turn copy rate items.length) m t.mem))))
      ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have need := N.deep
  have at_ : w.a.sp - word 640 + word 384 = w.a.sp - word 256 :=
    congrArg StackArea.sp (verify_area (w := w) (by omega))
  have base : verifyPrice j.H turn copy ≤ longVerifyPrice j.H turn copy rate items.length :=
    Nat.le_add_right _ _
  let A : Ask := verifyAsk j w heap prog program wit items room cap
  have H := h.asked S listed N V P version count few top (base.trans rich)
  refine H.runs_any ret (stack.trans at_.symm) thread args (fun t out => ?_)
    fun t x rest parts big size hash short parses C => ?_
  · rcases out with ⟨some, L, none⟩ |
      ⟨K, script, arr, capacity, text, size, rest, small, opens, S'⟩
    · obtain ⟨pc, sp, g, spent⟩ := L.raise (qs := A.longWrites) (fun _ => .tail _) base
      exact ⟨pc, sp.trans at_, g, .inl ⟨some, none, late_leaves (by omega) spent⟩⟩
    obtain ⟨pc, sp, g, nil, J, _, V'⟩ := h.started S (by omega) small S'
    exact ⟨pc, sp, g, .inr ⟨nil, .inl ⟨J, arr, text, size, script, rest, opens, V'⟩⟩⟩
  change items = x :: rest at parts
  have less : rest.length ≤ items.length := by rw [parts, List.length_cons]; omega
  have total : A.longPrice turn rate rest.length ≤
      longVerifyPrice j.H turn copy rate items.length := by
    have copies : j.H.charge (24 * rest.length) ≤ (rest.length + 1) * rate := L.price.2 _
    have all : 3 * rest.length * rate + (rest.length + 1) * rate ≤ (4 * items.length + 1) * rate :=
      (Nat.add_mul ..).symm.trans_le (Nat.mul_le_mul_right _ (by omega))
    change WitnessKeyHash.payCost j.H + turn + j.H.charge 96 +
      (j.H.charge 24 + 3 * rest.length * rate) + j.H.charge (24 * rest.length) + j.H.charge 24 ≤ _
    unfold longVerifyPrice verifyPrice
    omega
  have item := W.bytes x (parts ▸ .head _)
  refine C.finishes_long (front := [x]) H (.inr rfl)
    (h.crossing F L top W (total := items.length)) parts rfl (by omega)
    ?_ (Nat.le_add_left _ _) (total.trans rich)
    (fun u K arr capacity main rows all D => ?_) fun u ⟨y, mem, long⟩ leaves bad => ?_
  · exact item.1.mono fun _ => And.right
  · obtain ⟨pc, sp, g, nil, J, D'⟩ := h.stowed S (by omega) W (front := [x]) parts
      (total := items.length) D
    refine .done ⟨pc, sp, g, .inr ⟨nil, .inr ⟨J, arr, x.ptr, x.cap, _, rest, main, rows, big, less,
      (Ask.starts_hash size parts).mpr ⟨hash, short, parses, rfl, rfl, all⟩, ?_⟩⟩⟩
    exact { D' with spent := D'.spent.wider (fun _ => id) (Nat.add_le_add_left total _) }
  · obtain ⟨pc, sp, g, spent⟩ := leaves.raise (qs := A.longWrites) (fun _ => id) total
    exact .done ⟨pc, sp.trans at_, g, .inl ⟨bad, fun script stack starts =>
      absurd (((Ask.starts_hash size parts).mp starts).2.2.2.2.2 y mem) (Nat.not_le.mpr long),
      late_leaves (by omega) spent⟩⟩

end BtcLean.Impl.ISA.RV64.Loop
