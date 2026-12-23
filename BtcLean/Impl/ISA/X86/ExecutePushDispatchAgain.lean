import BtcLean.Impl.ISA.X86.ExecutePushReady

/-!
  # Dispatching a data push from a repeated x86-64 Step

  The linked wrapper is no longer on the path from Step to the
  dispatcher. The original script, images, table and guard are
  still available through the preserved memory and engine frame.

  Checked claims:
  * OP_0 appends a nil slice above any prefix that leaves room.
  * For a legal direct or prefixed push at the advanced cursor,
    Step reads the token and the dispatcher appends the slice
    at the current depth without charging an operation.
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

/-- The repeated Step entry handles OP_0 and the positive push opcodes
with the same stack and caller guarantees. -/
theorem PushReady.dispatchData
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal count s)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (code : DispatchImages p live old m)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (bound : bytes.length ≤ 10000)
    (read : Script.Token.read (getElem bytes pos ready.remaining.1) (bytes.drop (pos + 1)) =
      some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) :
    Spend.Parses rest ∧ ∃ u,
      ReadOpcode p s (child old) vm data bytes pos capacity.toNat token rest ordinal count u ∧
      Returns p u (PushedSlice p s (child old) vm main data bytes pos capacity.toNat
        d 1003 token ordinal count u) := by
  have keep := ready.kept
  have text : PushImages p s.mem (child old) vm :=
    ⟨(code.execute.after keep).1, code.execute.2.1, (code.dispatch.after keep).1,
      code.dispatch.2.1, (code.targets.after keep).1, code.targets.2.1,
      separate (free _ _ code.targets.2.2.1 code.targets.2.2.2),
      (engine.apart code.targets.2.2.1).storeField 176 88 (by decide), code.table⟩
  obtain ⟨pc, regs, flags, out, tls⟩ := s
  obtain ⟨addr, top, base, receiver, thread, _, lo, hi⟩ := ready.entry
  obtain ⟨idx, scripts, valid, _, tap, depth, minimal⟩ := ready.context
  dsimp only at addr top base receiver thread lo hi
  subst pc
  rw [← thread] at access
  have room : (readLE out (regs 14 + 16) 8).toNat < (child old).toNat := by
    rw [thread, keep _ _ image.guard image.apart]
    exact image.room
  have guard : DisjointRead (vm + 176) 88 (regs 14 + 16) 8 := by
    rw [thread]
    exact (engine.apart image.guard).storeField 176 88 (by decide)
  rcases push with ordinary | rfl
  · exact pushStep (fs := tls) (f := flags) access (images.method.after keep).1
      (image.next.after keep).1 top base receiver lo hi room idx scripts valid ready.input
      ready.remaining.1 (by omega) ctx.fits ctx.limit ready.remaining.2 ready.position
      ready.prior ready.charged text space ready.header guard tap depth minimal read ordinary limit
  obtain ⟨_, _, u, actual, tail, path⟩ := readOpcode (fs := tls) (f := flags)
    access (images.method.after keep).1 (image.next.after keep).1 top base receiver lo hi
    room idx scripts valid ready.input ready.remaining.1 (by omega) ctx.fits ctx.limit
    ready.remaining.2 ready.position ready.prior ready.charged
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans read))
  refine ⟨tail, u, path, ?_⟩
  exact path.pushSelected access ctx.fits text space ready.header guard room
    (.inr ⟨rfl, HandlerWith.pushNil⟩)
    (path.dispatchInitial access ctx.fits text.method text.code text.table guard room
      tap depth minimal (by decide) limit)

/-- The next Step call consumes a direct or prefixed push at
the represented position, appends the item and returns to Step.
The earlier stack entries survive and the suffix still parses. -/
theorem PushReady.dispatch
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal count s)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (code : DispatchImages p live old m)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (bound : bytes.length ≤ 10000)
    (read : Script.Token.read (getElem bytes pos ready.remaining.1) (bytes.drop (pos + 1)) =
      some (token, rest))
    (push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78)
    (limit : token.data.length ≤ 520) :
    Spend.Parses rest ∧ ∃ u,
      ReadOpcode p s (child old) vm data bytes pos capacity.toNat token rest ordinal count u ∧
      Returns p u (PushedSlice p s (child old) vm main data bytes pos capacity.toNat
        d 1003 token ordinal count u) := by
  exact ready.dispatchData engine free images image ctx code access space bound read
    (.inl push) limit

end BtcLean.Impl.ISA.X86.Execute
