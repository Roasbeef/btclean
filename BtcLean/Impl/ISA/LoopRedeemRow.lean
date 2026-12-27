import BtcLean.Impl.ISA.LoopRestored
import BtcLean.Impl.ISA.LoopSpare

/-!
  # The list of scripts with the redeem script

  For a P2SH input btcd allocates a new list with four rows. The first three hold
  the scripts, and the last one is free. If the redeem script leaves a witness
  program, then btcd stores the witness script there. These facts do not depend on
  the architecture.

  Checked claims:
  * The free row is apart from all words of the loop.
  * The list has space for one more script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w : Turn} {m heap : Memory} {need n off k : Nat} {arr b : Word}
  {J : Word → Prop}

/-- A part of a range that was free before is apart from the words of the loop. -/
theorem Primed.fresh_part (h : Primed j w m) (free : ∀ i < n, ¬j.H.live m (b + word i))
    (fits : off + k ≤ n) {q : Word × Nat} (mem : q ∈ stillWords j.pl.vm ∨
      q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) : Apart (b + word off, k) q := by
  have own : GoOwned j.p j.H w.a w.I q.1 q.2 m :=
    mem.elim (h.holds.still q) (h.holds.owned q)
  intro x hit other
  obtain ⟨i, lt, rfl⟩ := other.offset
  obtain ⟨o, less, eq⟩ := hit.offset
  refine free (off + o) (by dsimp only at less; omega) ?_
  have same : b + word (off + o) = q.1 + word i := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact eq
  rw [same]
  exact (own.safe.2 i lt).live

/-- The free row after the redeem script. -/
theorem redeem_row {text : Word} {cap : Nat} {script : List UInt8} :
    spareRows (j.relist arr 3 2 text cap script).pl 4 = [(arr + word 72, 24)] :=
  ite_eq_left (show 3 < 4 by decide)

/-- The new list for a P2SH input has a free row. The three rows before it are inputs. -/
theorem Primed.redeem_spare {text : Word} {cap spare : Nat} {script : List UInt8}
    {stack : List (List UInt8)} (h : Primed (j.under need) w m)
    (array : GoOwned j.p j.H w.a w.I arr 96 heap) (free : ∀ i < 96, ¬j.H.live m (arr + word i))
    (lined : arr.toNat % 8 = 0) (header : readLE heap (j.pl.vm + 144) 8 = 4) :
    Spare (j.relist arr 3 2 text cap script) (w.start (Hits (arr, 72)) stack 0 spare) 4 heap := by
  have fits : arr.toNat + 96 ≤ 2 ^ 64 := array.read.1
  refine ⟨header, ⟨lined, fits⟩, ?_, .inr ⟨show 3 < 4 by decide, by decide⟩, ?_⟩
  · exact ⟨show arr.toNat + 72 ≤ 2 ^ 64 by omega, fun i lt =>
      ⟨array.read.2 i (by change i < 72 at lt; omega), .inr (hits_offset lt)⟩⟩
  · rw [redeem_row]
    refine fun r one => ?_
    obtain rfl := List.mem_singleton.mp one
    have row := owned_part array (off := 72) (k := 24) (by decide)
    refine ⟨{ row with apart := fun x mem => mem.elim (row.apart x) fun hit => ?_ }, fun q mem =>
      Primed.fresh_part (j := j.under need) h free (show 72 + 24 ≤ 96 by decide) mem⟩
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (arr, 72)) hit
    dsimp only at lt ⊢
    rw [show arr + word i - (arr + word 72) = word i - word 72 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ring, word, word, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.Loop
