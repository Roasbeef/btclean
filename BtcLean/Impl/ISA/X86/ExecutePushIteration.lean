import BtcLean.Impl.ISA.X86.ExecutePushDispatchAgain
import BtcLean.Impl.ISA.X86.ExecutePushItem

/-!
  # An x86-64 push with a preserved caller frame

  The dispatch return must retain the actual argument slice,
  saved links, error state and live script for subsequent calls.

  Checked claims:
  * The same caller and cursor guarantees hold for OP_0.
  * From a repeated Step call at any free depth, a data push returns
    with a complete suffix, a new stack item and the caller's frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

/-- The data push has returned to Step with the exact new item,
the previous stack prefix and the original saved calls. -/
structure PushAfter (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main bp ra data : Word) (bytes : List UInt8) (pos cap d : Nat)
    (token : Script.Token) (ordinal count : Word) (t u w : State) : Prop where
  /-- The slice is appended and Step's cursor and counters are known. -/
  done : PushedSlice p t (child old) vm main data bytes pos cap d 1003 token ordinal count u w
  /-- The receiver, frame pointers and links are unchanged. -/
  saved : SavedCalls w.mem (child old) vm bp ra
  /-- The error data word stays nil. -/
  err : readLE w.mem (vm + 256) 8 = 0
  /-- The live bytes needed by later calls remain available. -/
  kept : Preserved live old 296 m w.mem
  /-- The new item still refers to the token's data in the original script. -/
  item : PushItem p w.mem main data bytes.length pos cap d token

/-- The linked push on a repeated Step returns with the caller
frame, all previous items and the newly appended item intact.
The cursor advances by exactly the encoded size of this token. -/
theorem PushReady.push
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) data index bytes pos capacity.toNat
      d ordinal count t)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (room : d < 1003) (bound : bytes.length ≤ 10000)
    (read : Script.Token.read (getElem bytes pos ready.remaining.1) (bytes.drop (pos + 1)) =
      some (token, rest))
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    bytes.drop (pos + token.byteSize) = rest ∧ Spend.Parses rest ∧
    ∃ u, ReadOpcode p t (child old) vm data bytes pos capacity.toNat token rest ordinal count u ∧
      Returns p u (PushAfter p live m old vm main (r 5) ra data bytes pos capacity.toNat d
        token ordinal count t u) := by
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  have space : PushSpace p (child old) vm main data bytes.length d 1003 :=
    { PushSpace.ofReturned h env image ctx outside with room }
  obtain ⟨valid, u, path, before, w, trace, ret, last, done⟩ :=
    ready.dispatch engine free images image ctx code access space bound read push limit
  obtain ⟨saved, err⟩ := path.savedAfter ready.saved access.apart
  have kept : Preserved live old 296 m u.mem := fun a n alive gap =>
    (path.kept (separate (free a n alive gap))
      ((engine.apart alive).storeField 176 88 (by decide))).trans (ready.kept a n alive gap)
  obtain ⟨calls, nil, live'⟩ :=
    done.savedAt h clear outside free room saved (err.trans ready.err) kept
  exact ⟨path.suffix, valid, u, path, before, w, trace, ret, last, done,
    calls, nil, live', done.item path ctx.fits⟩

/-- A repeated push, including OP_0, preserves the caller frame and
the old slots, then advances the cursor by the token width. -/
theorem PushReady.pushData
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) data index bytes pos capacity.toNat
      d ordinal count t)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (room : d < 1003) (bound : bytes.length ≤ 10000)
    (read : Script.Token.read (getElem bytes pos ready.remaining.1) (bytes.drop (pos + 1)) =
      some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) :
    bytes.drop (pos + token.byteSize) = rest ∧ Spend.Parses rest ∧
    ∃ u, ReadOpcode p t (child old) vm data bytes pos capacity.toNat token rest ordinal count u ∧
      Returns p u (PushAfter p live m old vm main (r 5) ra data bytes pos capacity.toNat d
        token ordinal count t u) := by
  rcases push with ordinary | nil
  · exact ready.push h env images image ctx code free clear outside room bound read ordinary limit
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  have space : PushSpace p (child old) vm main data bytes.length d 1003 :=
    { PushSpace.ofReturned h env image ctx outside with room }
  obtain ⟨valid, u, path, before, w, trace, ret, last, done⟩ :=
    ready.dispatchData engine free images image ctx code access space bound read (.inr nil) limit
  obtain ⟨saved, err⟩ := path.savedAfter ready.saved access.apart
  have kept : Preserved live old 296 m u.mem := fun a n alive gap =>
    (path.kept (separate (free a n alive gap))
      ((engine.apart alive).storeField 176 88 (by decide))).trans (ready.kept a n alive gap)
  obtain ⟨calls, nil, live'⟩ :=
    done.savedAt h clear outside free room saved (err.trans ready.err) kept
  exact ⟨path.suffix, valid, u, path, before, w, trace, ret, last, done,
    calls, nil, live', done.item path ctx.fits⟩

end BtcLean.Impl.ISA.X86.Execute
