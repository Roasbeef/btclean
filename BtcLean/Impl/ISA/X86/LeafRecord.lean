import BtcLean.Impl.ISA.LoopTapBase
import BtcLean.Impl.ISA.RV64.LoopTapped
import BtcLean.Impl.ISA.X86.LeafReady
import BtcLean.Impl.ISA.X86.LoopSwitched

/-!
  # The new Taproot data as the record of the script path on x86-64

  Checked claims:
  * The loop owns the two fields of the data that an opcode may change. The other fields are
    new inputs.
  * The fields have the values of a run that has not started, with the BIP342 budget.
  * The data gives the annex and the leaf hash for the BIP341 signature hash.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext tapleafHash witnessSerializedSize)
open BtcLean.Script.Taproot (annex?)

variable {j : Job} {w : Turn} {m heap : Memory} {new obj : Word} {items : List Item}
  {script : List UInt8} {cost : Nat}

/-- The loop owns the two fields that an opcode may change. They are apart from its other
words. -/
theorem LeafReady.owned (R : LeafReady j w new obj items script m heap)
    (h : Ready (j.under 256) w m) (old : j.ctx.sigVersion ≠ .tapscript) :
    ∀ q ∈ tapWords obj .tapscript,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ leafInputs new obj x) q.1 q.2 heap ∧
        ∀ r, r ∈ stillWords j.pl.vm ∨
          r ∈ cells (j.tapped obj).pl w.conds w.room j.ctx.sigVersion → Apart r q := by
  have whole : GoOwned j.p j.H w.a w.I obj 72 heap := R.object.owned h.frame
  have same : cells (j.tapped obj).pl w.conds w.room j.ctx.sigVersion =
      cells j.pl w.conds w.room j.ctx.sigVersion := by
    revert old
    cases j.ctx.sigVersion <;> simp [cells, tapWords, Job.tapped]
  have free : ∀ x, Hits (obj, 72) x → ¬j.H.live m x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact R.object.free i lt
  have part (k : Nat) (fits : k + 4 ≤ 72)
      (others : ∀ x, Hits (obj, 24) x ∨ Hits (obj + 28, 32) x ∨ Hits (obj + 64, 1) x →
        4 ≤ (x - (obj + word k)).toNat) :
      GoOwned j.p j.H w.a (fun x => w.I x ∨ leafInputs new obj x) (obj + word k) 4 heap ∧
        ∀ r, r ∈ stillWords j.pl.vm ∨
          r ∈ cells (j.tapped obj).pl w.conds w.room j.ctx.sigVersion →
            Apart r (obj + word k, 4) := by
    have own := PayToHash.part_owned whole k 4 fits
    have inner : ∀ x, Hits (obj + word k, 4) x → Hits (obj, 72) x :=
      Part.at_ (s := (obj, 72)) (word k) 4 (by
        rw [word, BitVec.toNat_ofNat]
        change k % 2 ^ 64 + 4 ≤ 72
        omega)
    refine ⟨{ own with apart := fun x mem => ?_ }, fun r mem x one two =>
      fresh_clear (j := j.under 256) h free x (inner x two) r (same ▸ mem) one⟩
    rcases mem with mem | mem | mem
    · exact own.apart x mem
    · refine Nat.le_of_not_lt fun hit => ?_
      obtain ⟨i, lt, rfl⟩ := (inner x hit).offset
      exact absurd mem (Nat.not_lt.mpr (R.apart i lt))
    · exact others x mem
  intro q mem
  simp only [tapWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine part 24 (by decide) fun x one => ?_
    simp only [Hits, word] at one ⊢
    bv_omega
  · refine part 60 (by decide) fun x one => ?_
    simp only [Hits, word] at one ⊢
    bv_omega

/-- The stored budget as a number of the Script rule. -/
theorem budget_word {n : Nat} (small : n < 2 ^ 31) :
    word n &&& 0xffffffff = (BitVec.ofInt 32 (n : Int)).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast, BitVec.toNat_and, show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- The fields for the opcodes have their first values. -/
theorem LeafReady.record (R : LeafReady j w new obj items script m heap) {J : Word → Prop}
    (mine : ∀ x, leafInputs new obj x → J x)
    (small : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31)
    (stack : List (List UInt8)) :
    TapHolds j.p J obj
      (.initial stack (witnessSerializedSize (items.map Item.bytes).reverse + 50)) heap
      .tapscript := by
  refine ⟨R.place.1, R.ready.position, R.ready.budget.trans ?_, ⟨?_, ?_⟩, ?_, R.ready.mark⟩
  · rw [WitnessTree.tapBudget, budget_word small]
    push_cast
    rfl
  · change 0 ≤ (witnessSerializedSize _ + 50 : Int)
    omega
  · change (witnessSerializedSize _ + 50 : Int) < 2 ^ 31
    omega
  · have read := R.object.read.field 64 1 (by decide)
    exact ⟨read.1, fun i lt => ⟨read.2 i lt, mine _ (.inr (.inr (.inr (hits_offset lt))))⟩⟩

/-- The inputs of all signatures of the script. -/
theorem LeafReady.signs (R : LeafReady j w new obj items script m heap) {J : Word → Prop}
    {ctx : SpendContext} {most : Nat}
    (B : TapBase j.p J heap j.pl.vm ctx (annex? (items.map Item.bytes).reverse) most)
    (mine : ∀ x, w.I x ∨ leafInputs new obj x → J x) :
    TapSigns j.p J heap j.pl.vm obj ctx (annex? (items.map Item.bytes).reverse)
      (tapleafHash 0xc0 script) most := by
  have read := R.object.read
  refine B.signs R.ready (fun x mem => mine x (.inl mem))
    (by simpa using read.field 0 65 (by decide))
    ⟨?_, fun i lt => mine _ (.inr (.inr (.inl (hits_offset lt))))⟩
    ⟨?_, fun i lt => mine _ (.inr (.inr (.inr (.inl (hits_offset lt)))))⟩
  · have := read.1
    omega
  · exact (read.field 28 32 (by decide)).1

end BtcLean.Impl.ISA.X86.Loop
