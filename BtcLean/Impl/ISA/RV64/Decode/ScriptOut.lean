import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Parse.ReadBytes

/-!
  # The result of readScriptBuf in btcd on RV64

  Checked claims:

  * `ScriptOut.step`: the reader has made a step in the script buffer, also if it
    returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function returns the decoded bytes `xs` at X10. They lie in the script buffer,
and the reader is behind them. If the bytes end too early, X13 has an error. -/
def ScriptOut (G : Program) (S : Given) (m : Memory) (b a : Word) (s : Arena)
    (x : Option (List UInt8 × List UInt8)) (q : Nat → Word) (heap : Memory) : Prop :=
  match x with
  | some (xs, rest) => q 13 = 0#64 ∧ q 11 = BitVec.ofNat 64 xs.length ∧
      q 12 = BitVec.ofNat 64 xs.length ∧ BufferAt G S heap b rest ∧
        Symbolic.Bytes heap (q 10) xs ∧
        ∃ t, ArenaStep G m heap a s t (q 10) xs.length (8 * G.fee) ∧
          Fresh G m heap [s.free] (q 10, xs.length)
  | none => q 13 ≠ 0#64 ∧ ∃ t p n, ArenaStep G m heap a s t p n (8 * G.fee) ∧
      Fresh G m heap [s.free] (p, n)

/-- In both cases the function has made a step in the script buffer. -/
theorem ScriptOut.step {G : Program} {S : Given} {m heap : Memory} {b a : Word} {s : Arena}
    {x : Option (List UInt8 × List UInt8)} {q : Nat → Word} (h : ScriptOut G S m b a s x q heap) :
    ∃ t p n, ArenaStep G m heap a s t p n (8 * G.fee) ∧ Fresh G m heap [s.free] (p, n) ∧
      ∀ xs rest, x = some (xs, rest) → p = q 10 ∧ n = xs.length := by
  obtain - | ⟨xs, rest⟩ := x
  · obtain ⟨_, t, p, n, step, fresh⟩ := h
    exact ⟨t, p, n, step, fresh, nofun⟩
  · obtain ⟨_, _, _, _, _, t, step, fresh⟩ := h
    refine ⟨t, _, _, step, fresh, fun _ _ eq => ?_⟩
    cases eq
    exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Decode
