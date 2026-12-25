import BtcLean.Impl.ISA.RV64.ExecutePushInitial

/-!
  # The first RV64 data push on a returned btcd engine

  NewEngine returns the initialized engine, its two scripts and
  empty stack headers. Execute selects scriptSig unless it is empty,
  in which case it starts with the locking script. The first Step
  reads a complete token, checks the payload and pushes its slice.

  Checked claims:
  * A leading OP_0 stores a nil slice in the first stack slot.
  * A direct or prefixed push with at most 520 data bytes reaches
    the checked returns from dispatchOpcode and executeOpcode.
  * Step resumes with the exact first slice, a depth of one, the
    cursor advanced by the token size and no charged operation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {old pair main alt script len sigCap ra capacity : Word}
  {live : Word → Prop} {respond : State → Option State}

/-- Execute has reached its first Step and followed the checked
tokenizer, opcode and dispatcher calls back to the Step continuation. -/
def FirstPush (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g data : Word) (bytes : List UInt8)
    (cap : Nat) (token : Script.Token) (rest : List UInt8) (s t : State) : Prop :=
  ∃ step, CheckedTrace p (invoke s ra) step ∧ AtStep s.mem (base old) vm ra g step ∧
    ReadPath p (base old) vm g data bytes 0 cap 0 0 token rest step t ∧
    SavedCalls t.mem (base old) vm ra ∧ readLE t.mem (vm + 256) 8 = 0 ∧
    Core.Heap.Preserved live old 296 m t.mem ∧
    PushPath p step.mem (dispatchBase old) vm main g data bytes 0 1003 0 cap 0 0 token t

/-- Execute consumes one bounded direct or prefixed push, or the
initial OP_0, from the script selected by the returned engine. -/
theorem firstPushInitial
    (ret : Returned p live respond old vm pair main alt r m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (lo : 1 ≤ token.opcode.toNat ∨ token = ⟨0, []⟩ ∧ EmptyDispatch p)
    (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) (ra : Word) :
    Spend.Parses rest ∧ CheckedArrives p (invoke s ra)
      (FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s) := by
  obtain ⟨_, _, actual, tail, t, run, step, entryRun, entry, path, saved, err, kept⟩ :=
    readFirst ret env images image ctx stack free apart ptr size space nonempty bound ra
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans parsed))
  refine ⟨tail, t, run, step, entryRun, entry, path, saved, err, kept, ?_⟩
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have initial := returnedFrame success
  have layout := ReadLayout.ofParser env images image ctx initial.engine clear free
  have h := pushStackOfReturn (.of success) env ctx free clear frame array
  have body := entryRun.mapped (code.after initial.kept).1 code.2.1.2
  have handler := entryRun.mapped (dispatch.after initial.kept).1 dispatch.2.1.2
  have engine := initial.engine
  have items := success.2.2.2.2.2.2.2.1
  have outside (a : Word) (n : Nat) (span : Span live a n) (away : DisjointRead old 296 a n) :=
    pushApart (frame.outside _ _ span away) (free _ _ span away)
  have room : (readLE step.mem (r 27 + 16) 8).toNat < (dispatchBase old + 104).toNat := by
    rw [entry.2.2.2.2.2, saved_framed _ _ _ _ _ _ layout.guardAway,
      initial.kept _ _ image.guard image.apart]
    exact dispatchRoom ctx.access.layout.write image.room
  obtain ⟨header, tap, depth, minimal⟩ := entry.pushContext success layout.apart
  rw [← pushTop old] at path layout
  have guard := outside _ _ image.guard image.apart
  have records := outside _ _ image.records ctx.outside.2.2.1
  have source := outside _ _ ctx.backing ctx.outside.1
  have apart := items.apart (ctx.backing.mono fun _ h => Or.inl (Or.inl h))
  have stack := array.storeField 176 296 (by decide)
  rcases lo with ordinary | zero
  · exact path.push layout nonempty ctx.fits ctx.limit parsed h body code.2.1 handler dispatch.2.1
      (engine.apart image.guard) guard room table records source (engine.apart ctx.backing)
      apart stack header tap depth minimal ordinary hi bounded
  exact path.pushInitial layout nonempty ctx.fits ctx.limit parsed h body code.2.1
    handler dispatch.2.1 (engine.apart image.guard) guard room table records source
    (engine.apart ctx.backing) apart stack header tap depth minimal (.inr ⟨rfl, rfl, zero⟩)
    hi bounded

/-- For the script selected by the returned engine, an initial
bounded data push runs from Execute entry through the two actual
returns to Step. The suffix after the pushed bytes parses completely. -/
theorem firstPush (ret : Returned p live respond old vm pair main alt r m script len sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (ptr : (if len = 0 then r 10 else script) = data)
    (size : (if len = 0 then r 11 else len) = word bytes.length)
    (space : (if len = 0 then r 12 else sigCap) = capacity)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (lo : 1 ≤ token.opcode.toNat) (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) (ra : Word) :
    Spend.Parses rest ∧ CheckedArrives p (invoke s ra)
      (FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s) := by
  exact firstPushInitial ret env images image ctx code dispatch table stack free apart frame
    array ptr size space nonempty bound parsed (.inl lo) hi bounded ra

end BtcLean.Impl.ISA.RV64.Execute
