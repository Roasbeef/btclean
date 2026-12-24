import BtcLean.Impl.ISA.RV64.OpCheckSigCall
import BtcLean.Impl.ISA.RV64.ParsePlace
import BtcLean.Impl.ISA.RV64.RecordCursorFits

/-!
  # The permissions of one RV64 CHECKSIG opcode call

  These facts do not depend on the memory. The stack area covers the frame of
  the opcode and the frames of all callees: the parser, the signature hash,
  the ECDSA package and errors.As.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The facts of one call that do not depend on the memory. The services are
the signature hash, the secp256k1 package and errors.As. -/
structure Frame (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (script sig key : List UInt8) : Prop where
  /-- The alignment, the stack area and the code of the parser. -/
  place : SigParse.Place p H a c.thread c.vm
  /-- The other code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The stack area covers the signature check and errors.As. -/
  deep : 424 + S.depth + V.depth ≤ a.depth ∧ E.depth ≤ a.depth
  /-- The hash call covers the frames of the earlier steps. -/
  hash : 296 ≤ S.depth
  /-- The frame has 1056 bytes. The caller's link and five argument slots
  follow. -/
  top : 1104 ≤ a.top
  /-- The limits of the current script. -/
  fits : c.cur.Fits script
  /-- The script length is in the range of the byte routines. -/
  small : script.length < 2 ^ 31
  /-- The key and the signature come from the script stack. -/
  limit : sig.length ≤ 520 ∧ key.length ≤ 520
  /-- The slices fit their capacities, which are valid Go slice capacities. -/
  caps : (sig.length ≤ c.slices.sigCap ∧ c.slices.sigCap < 2 ^ 63) ∧
    key.length ≤ c.slices.keyCap ∧ c.slices.keyCap < 2 ^ 63

end BtcLean.Impl.ISA.RV64.OpCheckSig
