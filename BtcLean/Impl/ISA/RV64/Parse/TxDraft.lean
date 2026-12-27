import BtcLean.Impl.ISA.RV64.Parse.TxFits
import BtcLean.Impl.ISA.RV64.Parse.TxVectors
import BtcLean.Impl.ISA.RV64.Parse.WitnessSearch

/-!
  # A transaction without its lock time in Core on RV64

  Checked claims:
  * `made_empty`: a header of zeros is an empty vector.
  * `made_bares`: inputs whose witness stacks have headers of zeros are inputs
    with empty witness stacks.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- All parts of the transaction but the lock time are in memory. The decoder
of the specification has only the lock time left to read. The bytes `tail` are
those behind the version. -/
structure TxDraft (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (most : Nat)
    (tail : List UInt8) (c : Nat) (rest : List UInt8) (xs : List SegwitInput) (ys : List TxOut)
    (make : UInt32 → Tx) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state between two calls. -/
  mid : TxMid p lib H cell kind v r m a b size o ver c rest heap
  /-- The inputs with their witness stacks. -/
  ins : Made H (vectorLayout fullLayout) (H.taken m) (r 2 - 176#64) xs heap
  /-- The outputs. -/
  outs : Made H (vectorLayout outputLayout) (H.taken m) (r 2 - 152#64) ys heap
  /-- The decoder has only the lock time left. -/
  plan : decodeRest ver tail = (Codec.decode (α := UInt32) rest).map fun z => (make z.1, z.2)
  /-- The parts of the transaction. -/
  fits : ∀ time, TxFits (make time) ver xs ys time
  /-- The room that is left. -/
  paid : c + 3 * rest.length ≤ most
  /-- Every step takes bytes. -/
  less : rest.length ≤ tail.length
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The argument. -/
  u22 : u 22 = r 10
  /-- The other registers. -/
  kept : Keeps [3, 4] u r

/-- The code has reached the lock time, or it has refused the transaction. -/
def TxDrafted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (most : Nat)
    (tail : List UInt8) (t : State) : Prop :=
  (∃ c rest xs ys make, t.pc = coreRV64ReadTxBase + 322#64 ∧
    TxDraft p lib H cell kind v r m a b size o ver most tail c rest xs ys make t.regs t.mem) ∨
  (decodeRest ver tail = none ∧ Thrown t)

variable {p : Permissions} {α : Type} {H : Heap (Data p)} {L : RowLayout α} {far : Word → Prop}
  {m heap : Memory} {h d : Word} {ins : List TxIn}

/-- A header of zeros. -/
theorem made_empty (eight : L.step % 8 = 0) (first : readLE heap h 8 = 0#64)
    (last : readLE heap (h + 8#64) 8 = 0#64) : Made H (vectorLayout L) far h [] heap := by
  have none : ∀ y, ¬Hits (0#64, L.step * 0) y := fun y hit => by simp [Hits] at hit
  exact made_vector eight first (by simpa using last) .nil (by simp)
    ⟨rfl, by simp, fun i lt => absurd lt (by simp)⟩ (fun i lt => absurd lt (by simp))
    fun y hit => absurd hit (none y)

/-- Inputs without witness data. -/
theorem made_bares (s : OpenVector H inputLayout m h d ins heap) :
    Made H (vectorLayout fullLayout) (H.taken m) h (ins.map bare) heap := by
  have rows : AllMade H fullLayout (H.taken m) d (ins.map bare) heap := fun i lt => by
    rw [List.length_map] at lt
    rw [List.getElem_map]
    have ⟨body, first, last, _⟩ := (s.rows i lt).body
    exact (made_full body (made_empty (by decide) first last)).away fun _ own => .inl own
  have count : (ins.map bare).length = ins.length := List.length_map _
  exact made_vector (by decide) s.first (by rw [count]; exact s.last) rows
    (by rw [count]; exact s.block.low) (by rw [count]; exact s.block.owned.toShown)
    (by rw [count]; exact s.block.taken) (by rw [count]; exact s.block.fresh)

end BtcLean.Impl.ISA.RV64.Parse
