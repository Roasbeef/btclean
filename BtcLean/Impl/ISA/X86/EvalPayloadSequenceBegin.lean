import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFirst

/-!
  # Starting a nonempty x86-64 push sequence at EvalScript

  The checked prologue and first read use the null main stack and
  reader vectors. The first helper performs separate allocations.

  Checked claims:
  * The first depth check leaves the exact first item, original caller
    and unread suffix at the common iteration checkpoint.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

variable {program : List UInt8} {h : Mark} {dest : Word}

/-- Starting with empty vectors, the interpreter reads and inserts
the first payload and retains the caller's checked exit frame. -/
theorem begin
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response bias fn sp low fs err canary ret data stop r f m
      (op :: tail) (token :: tokens)) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ h heap ptr,
      History p live response bias fn sp low fs data stop (op :: tail) ⟨base, r, f, m, fs⟩ h ∧
      Current p live r m base low sp fs err ret stop h ∧ Suffix data (op :: tail) h.cursor h.rest ∧
      ExitFrame p heap base sp fs ret err r ∧ h.rest = rest ∧ h.items = [(ptr, token.data)] := by
  obtain ⟨buf, ⟨pc, regs, flags, mem, seg⟩, first, facts, state⟩ :=
    readyWithCounters prog env empty apart small off parse pos size runtime.reader
  have loc := state.1
  have thread := state.2.1
  dsimp only at loc thread
  subst pc seg
  obtain ⟨_, _, _, _, _, _, dst, _, _, _, _, _, _, _, nulls, reader, payload,
    inputs, heap, frame, exit, kept⟩ := id state
  obtain ⟨allocations, lib⟩ := runtime.first token tokens rfl
  obtain ⟨header, bytes⟩ := allocations _ _ first rfl reader
  have bulk := lib.after first env frame kept reader
  obtain ⟨array, ptr, t, calls, alloc, storage, filled⟩ :=
    Payload.insert inputs (dst.symm ▸ nulls) payload reader pos size header bytes bulk
  obtain ⟨u, trace, point⟩ :=
    firstPoint env prog.ready.text off pos first state facts calls alloc storage filled
  let h : Mark := ⟨u, array, 1, [(ptr, token.data)], buf, token.data.length, token.data,
    data + word token.byteSize, rest⟩
  have suffix : Suffix data (op :: tail) data (op :: tail) := ⟨0, by simp [word], by simp, rfl⟩
  exact ⟨h, heap, ptr, ⟨h, ⟨op, tail, token, rest, buf, array, ptr, _, t, u,
    rfl, parse, first, calls, trace, point.site, rfl⟩, .refl⟩, ⟨point, le_rfl⟩,
    suffix.drop parse, exit, rfl, rfl⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
