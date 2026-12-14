import BtcLean.Impl.ISA.RV64.EvalPayloadRedispatch

/-!
  # Two nonempty push encodings from the RV64 interpreter entry

  The initial payload goes into a new stack element. The second
  reader can overwrite its old vector or grow it. On both paths
  the interpreter must pass the first element's end address when
  calling the insertion helper again.

  Checked claims:
  * Any two legal nonempty data pushes, with any suffix, reach the
    second insertion with both payloads intact in separate storage.
  * The second vector has the larger capacity and its own length.
    The cursor reflects both encodings and the opcode index is one.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor old buf fresh ptr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t call : State} {cap n : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- After either read the active buffer is a fresh allocation of
the larger length, disjoint from everything live during the call. -/
theorem SecondPath.buffer
    (path : SecondPath p live response base sp old cap buf n call t) :
    Heap.Fresh live p.readable p.writable 0 0 buf (max cap n) := by
  unfold SecondPath at path
  split at path
  · rename_i fits
    obtain ⟨rfl, space, _⟩ := path
    rwa [max_eq_left fits]
  rename_i grow
  rw [max_eq_right (Nat.le_of_not_le grow)]
  obtain ⟨_, owned, write, aligned, limit, _⟩ := path
  exact ⟨owned, write, aligned, limit, fun i hi => by omega⟩

/-- From the linked interpreter entry, two successful pushes bring
the original stack item and the second reader vector to the next
insertion call. Any remaining script bytes are still unexecuted. -/
theorem secondCopy
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, suffix))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (allocations : Allocations p live response (bias + coreRV64EvalScriptBase) sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (lib : Library p live response bias fn sp r m token.data.length)
    (object : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (stack : DisjointRead (r 10) 24 (r 11) 32)
    (away : DisjointRead (r 10) 24 data (op :: tail).length)
    (growth : Growth p live response (bias + coreRV64EvalScriptBase) fn sp token.data.length
      (Output.payload (next :: rest)).length ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    let cap := token.data.length
    let n := (Output.payload (next :: rest)).length
    ∃ buf fresh ptr entry copied loop call dest t u,
      Allocated p live response base sp buf cap ⟨base, r, m⟩ entry ∧
      Insertion p live response base fn sp buf fresh ptr cap entry copied ∧
      Heap.Fresh live p.readable p.writable 0 0 buf cap ∧
      StackMove.Allocation (withBuffer live buf cap) p fresh ∧
      Heap.Fresh (StackCopy.withHeader (withBuffer live buf cap) fresh)
        p.readable p.writable 0 0 ptr cap ∧
      CheckedTrace p copied loop ∧
      Following p live base sp guard canary (data + word token.byteSize) stop
        buf fresh ptr r token.data m loop ∧
      ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest) ∧
      EndAt loop.mem (r 11) stop ∧ CheckedTrace p loop call ∧
      ReaderCall base loop.regs loop.mem call ∧
      SecondPath p (withStack live fresh ptr cap) response base sp buf cap dest n call t ∧
      ReadBack p live base sp guard canary (data + word token.byteSize) stop dest fresh ptr
        (max cap n) r token.data (next :: rest) m t ∧
      CheckedTrace p t u ∧
      NextCopy base sp stop (data + word token.byteSize) dest fresh (max cap n) r item t.mem u ∧
      Heap.Fresh (withStack live fresh ptr cap) p.readable p.writable 0 0 dest (max cap n) ∧
      Output.Header u.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds u.mem fresh ptr (ptr + word cap) token.data := by
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, first, calls, reader, alloc,
    storage, trace, head, script, endAt, invoke, args, path, state⟩ :=
    second prog env copy maximum readable small off parse pos size runtime allocations
      lib object low stack away growth
  have exec := prog.ready.exec
  have span := copy.reserved.image
  have start := first.mapped prog.ready.text exec span
  have before := CheckedTrace.mapped (trace.trans invoke) (calls.mapped start exec span) exec.2
  have image := path.mapped before exec (priorStack fresh ptr token.data.length span)
  obtain ⟨u, run, fields, top, item⟩ :=
    state.dispatch image exec prog.access prog.aligned copy.copy.stackVec.2.1
      copy.copy.stackVec.2.2.2.1 off readNext positive limit
  exact ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, u, first, calls, reader, alloc,
    storage, trace, head, script, endAt, invoke, args, path, state, run, fields, path.buffer,
    top, item⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
