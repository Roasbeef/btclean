import BtcLean.Impl.ISA.X86.EngineWitnessSigningGrant

/-!
  # The ordinary signing allocation footprint

  Checked claims:
  * The allocator changes only its private lower stack and
    the new 32-byte area. The saved link lies in the lower region.
    The space between the two live caller regions is available for
    the writer's closure.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {w : State}

/-- The permitted writes are below the working message, in the
temporary area immediately above it, or in the digest buffer. -/
def SigningHeld (m heap : Memory) : Prop :=
  ∀ x n, DisjointRead 0x7000 (shaScratch signingSP + 72) x n →
    DisjointRead (signingSP + 136) 104 x n →
    DisjointRead singlePtr 32 x n → readLE heap x n = readLE m x n

/-- Successive calls can use the same three areas. -/
theorem SigningHeld.trans {out : Memory} (a : SigningHeld m heap)
    (b : SigningHeld heap out) : SigningHeld m out :=
  fun x n u v w => (b x n u v w).trans (a x n u v w)

/-- Every modified byte lies below the four new transaction arrays. -/
theorem SigningHeld.low (held : SigningHeld m heap) :
    Framed m heap 0x7000 (0x4070000 - 0x7000) := by
  intro x n gap
  exact held x n (gap.storeField 0 _ (by decide))
    (gap.storeField (shaScratch signingSP + 136) _ (by decide))
    (gap.storeField (singlePtr.toNat - 0x7000) _ (by decide))

/-- The actual pushed link, arbitrary scratch and zeroed allocation
all fall in the permitted footprint. No higher byte may be affected. -/
theorem SigningGrant.held (req : SigningRequest w k) (answer : SigningGrant scratch k g) :
    SigningHeld w.mem g.mem := by
  intro x n below _ buffer
  have stack : DisjointRead 0x7000 (shaScratch signingSP) x n :=
    below.storeField 0 _ (by omega)
  have link : DisjointRead signingSP 8 x n :=
    below.storeField (shaScratch signingSP) 8 (by omega)
  rw [answer.mem, LegacyBuffer.clear_frame _ _ _ _ _ buffer,
    clobber_frame _ _ _ _ _ stack, req.mem, link.read_store]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
