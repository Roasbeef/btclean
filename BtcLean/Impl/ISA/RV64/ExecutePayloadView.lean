import BtcLean.Impl.ISA.RV64.ExecuteReadPayload
import BtcLean.Impl.ISA.RV64.ExecutePushFirst

/-!
  # A nonempty RV64 operand aliases the source script

  The machine's data pointer is past both the opcode and its
  length field. The positive length keeps this offset inside the
  slice even when its capacity is exactly its length.

  Checked claims:
  * A nonempty data push gives a readable range of original input
    bytes, protected across all later calls that preserve live data.
  * Both direct and length-prefixed pushes use this range.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

variable {buf len capacity : Word} {token : Script.Token} {pk rest : List UInt8}
  {step u : State}

/-- The original caller memory holds the payload in the protected
part of the script, away from constructor stores. -/
structure PayloadView (p : Permissions) (live : Word → Prop) (m : Memory)
    (old buf : Word) (bytes : List UInt8) : Prop where
  /-- The slice is readable at the byte level. -/
  access : Span p.readable buf bytes.length
  /-- The constructor and runtime preserve the underlying bytes. -/
  backing : Span live buf bytes.length
  /-- The constructor slots do not alias the bytes. -/
  outside : DisjointRead old 296 buf bytes.length
  /-- Its length fits a signed Go integer. -/
  limit : bytes.length < 2 ^ 63
  /-- Each byte is the one supplied by the independent token read. -/
  contents : ∀ j (hj : j < bytes.length), m (buf + word j) = bytes[j].toBitVec

/-- Every preserved memory has the same bytes at the payload address. -/
theorem PayloadView.after (view : PayloadView p live m old buf bytes)
    (kept : Preserved live old 296 m heap) :
    ∀ j (hj : j < bytes.length), heap (buf + word j) = bytes[j].toBitVec :=
  fun j hj => (kept.byte view.backing view.outside hj).trans (view.contents j hj)

/-- The actual pointer passed to executeOpcode by the first Step
addresses the original input for any nonempty data push. -/
theorem ReadPath.payloadView
    (path : ReadPath p (base old) vm g data pk 0 capacity.toNat 0 0 token rest step t)
    (layout : ReadLayout p (base old) vm g data pk)
    (ctx : ParseInput p live m old g data capacity pk)
    (kept : Preserved live old 296 m t.mem)
    (nonempty : 0 < pk.length)
    (parsed : Script.Token.read pk[0] (pk.drop 1) = some (token, rest))
    (positive : 0 < token.data.length) :
    PayloadView p live m old (sliceBase data 0 capacity.toNat token.opcode) token.data := by
  obtain ⟨ptr, _, _, _, _, access, view⟩ :=
    path.payload layout nonempty ctx.fits ctx.limit parsed positive
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call, post⟩ := path
  have arg := call.2.2.2.2.2.2.1
  rw [arg] at ptr access view
  let start := 0 + 1 + Script.Token.lengthFieldSize token.opcode
  have consumed := post.1
  unfold Script.Token.byteSize at consumed
  have full : start + token.data.length ≤ pk.length := by unfold start; omega
  have liveBytes : Span live (sliceBase data 0 capacity.toNat token.opcode) token.data.length :=
    ptr.symm ▸ ctx.backing.field start token.data.length full
  have apart : DisjointRead old 296 (sliceBase data 0 capacity.toNat token.opcode)
      token.data.length := ptr.symm ▸ ctx.outside.1.field start token.data.length full
  have := ctx.fits.trans_lt ctx.limit
  refine ⟨access, liveBytes, apart, by omega, ?_⟩
  exact fun j hj => (kept.byte liveBytes apart hj).symm.trans (view j hj)

end BtcLean.Impl.ISA.RV64.Execute
