import BtcLean.Impl.ISA.RV64.Parse.RawAt

/-!
  # Shared pointers to transactions on RV64

  Checked claims:
  * `made_ref`: a pointer to a finished transaction in new memory is a finished
    record.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Chain Wide

/-- A shared pointer to a transaction. The second word is the address of the
counter. -/
def refLayout : RowLayout Tx where
  holds := TxRefAt
  step := 16
  live _ := True
  core i := i < 8
  within _ := trivial
  mono := Tighter.txRef

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a b : Word} {tx : Tx}
  {m : Memory}

/-- A pointer to a finished transaction. -/
theorem made_ref (body : Made H txLayout far b tx m) (ptr : readLE m a 8 = b)
    (shown : Shown p.readable 8 (b, 128)) (own : H.Owned m b 128)
    (fresh : ∀ y, Hits (b, 128) y → ¬far y) : Made H refLayout far a tx m := by
  obtain ⟨_, parts, new, all⟩ := body
  refine ⟨trivial, fun y => parts y ∨ Hits (b, 128) y, fun y mem => mem.elim (new y) fun hit =>
    ⟨own.hit (r := (b, 128)) hit, fresh y hit⟩, fun c out record moved keep => ⟨?_, b, ?_, ?_⟩⟩
  · exact shut_given record fun y hit => .inr hit
  · have := moved.field 0 8 (by decide) fun i _ lt => lt
    rwa [show word 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, ptr] at this
  · refine Tighter.tx (shut_tighter ?_) (all b out shown (fun i lt _ => keep _ (.inr ?_))
      fun y mem => keep y (.inl mem))
    · rintro y (mem | hit)
      · exact .inl (.inl mem)
      · exact .inl (.inr hit)
    · exact hits_offset lt

end BtcLean.Impl.ISA.RV64.Parse
