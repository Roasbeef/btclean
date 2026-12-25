import BtcLean.Impl.ISA.RV64.EcdsaCall
import BtcLean.Impl.ISA.RV64.EcdsaRecord
import BtcLean.Impl.ISA.RV64.SavedStackGet
import BtcLean.Impl.ISA.RV64.SchnorrCheck
import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The record `Replied`

  A return with a result in the low byte. No byte that the caller uses has
  changed.

  Checked claims:
  * Linked code stays loaded while the inputs do, also with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {S sp g c link : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {key der hash : List UInt8}

/-- A return with a result in the low byte. No byte that the caller uses has
changed. -/
structure Replied (H : GoHeap) (fee : Nat) (bit : Bool) (s t : State) : Prop where
  /-- Control is back at the caller. -/
  back : Back s t
  /-- The result. -/
  bit : t.regs 10 &&& 0xff = if bit then 1 else 0
  /-- The call may take from the heap. -/
  grown : H.Grown fee s.mem t.mem
  /-- Bytes in use keep their values. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → t.mem x = s.mem x

/-- Linked code stays loaded while the inputs do, also with more inputs. -/
theorem linkedMore {J : Word → Prop} {heap : Memory}
    {x : Word × Array (BitVec 8)} (h : Linked p I start x) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : Linked p J heap x :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

end BtcLean.Impl.ISA.RV64.WitnessVerify
