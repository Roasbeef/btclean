import BtcLean.Impl.ISA.X86.ExecutePushStage

/-!
  # One checked token on a repeated x86-64 Step

  Checked claims:
  * A nil push advances the cursor and preserves earlier slots.
  * Executing at the sum of the prior token widths preserves all
    previous slices and all reads outside the push's write regions.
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

variable {tokens prior more : List Script.Token}

variable {op : UInt8} {tail : List UInt8}

/-- The next complete bounded data push extends the stage by one slot
even when its payload is empty. -/
theorem PushReady.extendData
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) data index bytes
      (pushWidth tokens) capacity.toNat tokens.length (word tokens.length) 0 t)
    (items : PushItems p t.mem main data bytes.length capacity.toNat tokens)
    (suffix : bytes.drop (pushWidth tokens) = op :: tail)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (room : tokens.length ≤ 1000)
    (read : Script.Token.read op tail = some (token, rest))
    (kind : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) :
    CheckedArrives p t (fun out => PushFrame (child old) vm main t.mem out.mem ∧
      PushControl vm t.mem out.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
        capacity.toNat (tokens ++ [token]) rest out) := by
  rw [List.drop_eq_getElem_cons ready.remaining.1] at suffix
  obtain ⟨rfl, rfl⟩ := List.cons.inj suffix
  obtain ⟨_, _, call, next, _, out, trace, _, last, after⟩ :=
    ready.pushData (.of h) env images image ctx code free clear outside (by omega) bound read
      kind limit
  have retained := items.keep ctx ready.kept after.kept after.done.previous
  have space : PushSpace p (child old) vm main data bytes.length tokens.length 1003 :=
    { PushSpace.ofReturned (.of h) env image ctx outside with room := by omega }
  have control := (after.done.fields next (space.away.storeField _ _ space.fits)
    (separate clear) ready.context).2
  obtain ⟨addr, _, _, _, goroutine, segment, _⟩ := ready.entry
  exact ⟨by rw [addr]; decide, out, next.trace.trans (trace.tail last),
    after.done.frame next (by omega), control, retained.append after.item, _, token, t, call,
    rfl, segment, goroutine, ready.context, next, trace.tail last, after⟩

/-- At a repeated Step the checked read appends one slice above
the existing stack. Only the known push regions may change. -/
theorem PushReady.extendStage
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) data index bytes
      (pushWidth tokens) capacity.toNat tokens.length (word tokens.length) 0 t)
    (items : PushItems p t.mem main data bytes.length capacity.toNat tokens)
    (suffix : bytes.drop (pushWidth tokens) = op :: tail)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (room : tokens.length ≤ 1000)
    (read : Script.Token.read op tail = some (token, rest))
    (positive : 0 < token.data.length) (limit : token.data.length ≤ 520) :
    CheckedArrives p t (fun out => PushFrame (child old) vm main t.mem out.mem ∧
      PushControl vm t.mem out.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
        capacity.toNat (tokens ++ [token]) rest out) := by
  exact ready.extendData items suffix h env images image ctx code free clear outside bound
    room read (.inl (Spend.pushBounds read positive)) limit

end BtcLean.Impl.ISA.X86.Execute
