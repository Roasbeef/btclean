import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.LengthFrame.Measuring
import BtcLean.Impl.ISA.RV64.Chain.LengthFrame.Site
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.SizePrefix

/-!
  # The frame of Core's size computation on RV64

  `SerializeTransaction` writes to a stream that only counts. Its parts add
  the sizes of the inputs, the outputs and the witness stacks. Between them the
  function keeps the same frame.

  Checked claims:
  * `ScriptAt.size`: the word in a script object gives the size of the script
    in both forms of storage.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {cell counter a b w w' : Word} {m heap : Memory}
  {r u : Nat → Word} {bytes : List UInt8}

/-- A list of bytes with its prefix. -/
def packedSize (n : Nat) : Nat := prefixSize n + n

/-- The registers between the parts of the function: the flag for witnesses,
the end of the inputs, the transaction, the first input and the number of
inputs. -/
structure Fields (flag last tx first count : Word) (u : Nat → Word) : Prop where
  /-- Whether to write witnesses. -/
  u9 : u 9 = flag
  /-- The end of the inputs. -/
  u18 : u 18 = last
  /-- The transaction. -/
  u19 : u 19 = tx
  /-- The first input. -/
  u21 : u 21 = first
  /-- The number of inputs. -/
  u23 : u 23 = count

/-- The size of a script behind the word in its object. The code subtracts 29
if the bytes are not inline. -/
theorem ScriptAt.size (h : ScriptAt p a bytes m) : ∃ v, readLE m (a + 28#64) 4 = v ∧
    ((v.setWidth 32).signExtend 64 = BitVec.ofNat 64 bytes.length ∧ bytes.length ≤ 28 ∨
      28 < ((v.setWidth 32).signExtend 64).toNat ∧
        (((v.setWidth 32).signExtend 64 + 18446744073709551587#64).setWidth 32).signExtend 64 =
          BitVec.ofNat 64 bytes.length) := by
  obtain ⟨_, small, data, stored, _⟩ := h
  refine ⟨_, rfl, ?_⟩
  rcases stored with ⟨size, short, _⟩ | ⟨size, _⟩
  · rw [show readLE m (a + 28#64) 4 = _ from size]
    exact .inl ⟨by rw [word, narrow_ofNat, signed_small small], short⟩
  · rw [show readLE m (a + 28#64) 4 = _ from size]
    exact .inr (Core.Count.externalS small)

end BtcLean.Impl.ISA.RV64.Chain
