import BtcLean.Impl.ISA.X86.EvalInitialLayout

/-!
  # Growing the occupied signature array to hold the key

  The full case in the x86-64 helper allocates a two-element array,
  moves the null signature, copies the key and deletes the old array.
  The linked depth check then returns to the position update.

  Checked claims:
  * The caller sees the two slots in order and the full key reader.
  * Growth preserves the return frame and the consumed cursor.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

/-- A completed key insertion leaves exactly two slots. The next
cursor and the return frame are live at the position update. -/
structure ReadyExit (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (base low sp fs err ret stop array cursor buf ptr : Word)
    (token : Script.Token) (t : State) : Prop where
  /-- The depth check has reached the ordinary continuation. -/
  pc : t.pc = base + 723
  /-- The incoming thread base is unchanged. -/
  tls : t.fsBase = fs
  /-- The original frame and script are still selected. -/
  regs : Live sp (r 6) t.regs
  /-- The caller can return with the original saved state. -/
  frame : Frame p live r m low sp fs err ret stop t.mem
  /-- The full array stores first the empty signature and then the key. -/
  stored : Slots p live t.mem (r 7) [(0, []), (ptr, token.data)] array 2 buf token.data.length
  /-- The reader holds the complete public key. -/
  reader : Output.Holds t.mem (sp + 288#64) buf (buf + word token.data.length) token.data
  /-- The next cursor follows the key. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor + word token.byteSize

/-- A key after OP_0 grows the one-slot array to two and passes the
combined stack depth check. The first header remains a null vector. -/
theorem KeyRead.grow
    (h : KeyRead p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop
      old cursor buf token s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (parse : Script.Token.read op tail = some (token, rest))
    (size : 0 < token.data.length ∧ token.data.length ≤ 520)
    (runtime : FullRuntime p (inserting live buf token.data.length [(0, [])]) response
      bias fn sp low fs (r 7) old buf 1 token.data.length s) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array ptr t u, FullVia p (inserting live buf token.data.length [(0, [])]) response
      bias fn sp low fs (r 7) old array buf ptr 1 token.data.length s t ∧
      CheckedTrace p t u ∧
      ReadyExit p live r m base low sp fs err ret stop array cursor buf ptr token u := by
  obtain ⟨pc, rs, flags, heap, seg⟩ := s
  have loc := h.pc
  have thread := h.tls
  dsimp only at loc thread env
  subst pc seg
  have layout := h.full prog env size
  obtain ⟨array, ptr, t, calls, slots, payload, _, ready, result⟩ :=
    fullPush layout h.regs.1 h.regs.2.1 h.yes h.frame.version h.active h.opcode parse runtime
  obtain ⟨u, trace, site, tls, rsp, rbp, script, _, final⟩ := fullLimit layout ready result
  have space := h.slots.contents.2.1.withReader h.slots.contents.2.2 h.slots.reader
  have added := growEntries final h.slots.contents.1 space.1
    (env.copy.frame.mono fun _ h => .inl h) (env.copy.output.1.mono fun _ h => .inl h)
    size.1 slots payload
  have keep : Updated live low sp (r 7) heap u.mem :=
    fun _ _ span gap _ away => final.effects _ _ (span.mono fun _ h => .inl (.inl h)) gap away
  have same := keep.slot env
  have key := env.copy.key
  refine ⟨array, ptr, t, u, calls, trace, site, tls, ⟨rsp, rbp, script.trans h.regs.2.2⟩,
    ?_, installedSlots (by simp) (by simp) final.head added space.2.2,
    final.reader, (same _ _ (by decide) (by decide)).trans h.iter⟩
  have external (a : Word) (j : Nat) (region : Numeric.Outside live low (r 7) a j)
      (safe : DisjointRead sp 1848 a j) :=
    keep _ _ region.1 (region.2.1.storeField 16 120 (by decide))
      (safe.storeField 112 8 (by decide)) region.2.2
  exact h.frame.after (fun _ _ fits gap _ _ => same _ _ fits (by omega))
    (external _ _ ⟨key.1, key.2.2.2⟩ prog.caller.2.1) external (keep.mapped env prog.write)

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
