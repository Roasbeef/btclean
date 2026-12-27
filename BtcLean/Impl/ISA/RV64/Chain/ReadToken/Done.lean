import BtcLean.Impl.ISA.Core.ScriptRange
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Site

/-!
  # The result of Core's script reader

  The reader puts the data of the token into the caller's vector. If the block
  of the vector is too small, the vector gets a new one, and the old one goes
  back to the allocator.

  Checked claims:
  * `TokenRead.keeps`: other bytes in use keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {r : Nat → Word}
  {ptr b d value : Word} {c e : Nat} {bytes data : List UInt8} {m heap : Memory}
  {gone : List (Word × Nat)}

/-- The reader has returned `value`. The vector has the bytes `data` in the
block at `d`, which has room for `e` bytes. -/
structure TokenRead (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (ptr b : Word) (c : Nat)
    (bytes : List UInt8) (m : Memory) (data : List UInt8) (d : Word) (e : Nat)
    (gone : List (Word × Nat)) (value : Word) (heap : Memory) : Prop where
  /-- The vector. -/
  vector : ByteVector p H (r 13) data d e heap
  /-- The effect on other memory. -/
  step : Since H gone (readRanges r b c) data.length m heap
  /-- At most the old block has gone back to the allocator. -/
  gone : ∀ g ∈ gone, g = (b, c) ∧ 0 < c
  /-- The vector has its old block or a new one. -/
  block : (d = b ∧ e = c) ∨ Unused H m (d, e)
  /-- The data are those of the token. -/
  token : ∀ t rest, Scan.read bytes = some (t, rest) → data = t.data
  /-- The cursor, the opcode and the result. -/
  read : Core.ReadResult bytes ptr (readLE heap (r 10) 8) (readLE heap (r 12) 4) value

/-- Other bytes in use keep their values. -/
theorem TokenRead.keeps (h : TokenRead p H r ptr b c bytes m data d e gone value heap) :
    H.Keeps (readRanges r b c) m heap := by
  refine h.step.keeps.parts fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨(b, c), by simp [readRanges], (h.gone q mem).1 ▸ .refl⟩
  · exact ⟨q, mem, .refl⟩

end BtcLean.Impl.ISA.RV64.Chain
