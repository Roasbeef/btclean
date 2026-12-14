import BtcLean.Impl.ISA.RV64.EvalPayloadAfterAppend

/-!
  # Two copied nonempty pushes in the linked RV64 interpreter

  The second reader can reuse or replace the first buffer.
  The second insertion allocates two slots, moves the original
  header and releases its old storage. Execution stops at the
  interpreter's depth check before any suffix or cleanup runs.

  Checked claims:
  * Two nonempty pushes from the interpreter entry produce two
    separate stack items and the intact second reader vector.
  * The return link, saved caller state and next script byte agree
    with this same checked execution. The retired array is outside
    the release contract.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

open StackCopy (beforeMove bothArrays afterMove Grown)

/-- From the interpreter entry the checked execution returns from
the second insertion to the depth check. The two payloads are in
order, the reader retains the larger capacity, and the cursor
points past both encodings to exactly the remaining script bytes. -/
theorem secondGrowth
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
      item.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (tables : AppendTables p live m (bias + coreRV64EvalScriptBase) sp r)
    (library : AppendLibrary p live bias fn sp r m item.data.length)
    (calls : AppendCalls p live response (bias + coreRV64EvalScriptBase) fn sp stop
      (data + word token.byteSize) r token.data.length item m) :
    let base := bias + coreRV64EvalScriptBase
    let cursor := data + word token.byteSize
    let cap := max token.data.length item.data.length
    ∃ buf fresh ptr dest t u array addr v,
      let extra := appending live ptr dest token.data.length cap
      ReachedAppend p live response base fn sp buf fresh ptr dest token.data.length
        item.data.length ⟨base, r, m⟩ t ∧
      CheckedTrace p t u ∧ NextCopy base sp stop cursor dest fresh cap r item t.mem u ∧
      ReadBack p live base sp guard canary cursor stop dest fresh ptr cap r token.data
        (next :: rest) m t ∧
      Heap.Fresh extra p.readable p.writable 0 0 fresh 24 ∧
      Heap.Fresh live p.readable p.writable 0 0 ptr token.data.length ∧
      Heap.Fresh (withBuffer live ptr token.data.length) p.readable p.writable 0 0 dest cap ∧
      ViaAppend p extra response base fn sp fresh dest array addr item.data.length u v ∧
      Heap.Fresh (beforeMove extra fresh 1) p.readable p.writable 0 0 array 48 ∧
      Heap.Fresh (bothArrays extra fresh array 1) p.readable p.writable 0 0 addr item.data.length ∧
      Span (fun a => ¬afterMove extra array addr 1 item.data.length a) fresh 24 ∧
      Grown extra u.regs (sp + -112) fresh array addr 1 u.mem item.data v ∧
      Pair v.mem (r 10) sp dest ptr array addr cap token.data item.data ∧
      AfterAppend p live base sp guard canary cursor stop r item m v ∧
      EndAt v.mem (r 11) stop ∧ ScriptRange v.mem (cursor + word item.byteSize) stop suffix := by
  have payload : Output.payload (next :: rest) = item.data := by
    rw [Output.payload, Scan.read, readNext]
  have start := secondCopy prog env copy maximum readable small off parse pos size readNext
    positive limit runtime allocations lib object low stack away (by rw [payload]; exact growth)
  rw [payload] at start
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, dest, t, u, first, insert, reader, alloc,
    storage, trace, head, _, _, invoke, args, path, state, steps, site, active, _, oldItem⟩ := start
  have reached : ReachedAppend p live response (bias + coreRV64EvalScriptBase) fn sp buf fresh
      ptr dest token.data.length item.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩ t :=
    ⟨entry, copied, loop, call, first, insert, reader, alloc, storage, trace, head.1,
      invoke, args, path⟩
  obtain ⟨old, dataBlock, temp, _, _⟩ := appendStorage alloc storage active
  obtain ⟨array, addr, v, via, block, newItem, free, grown⟩ :=
    append copy env maximum tables library positive limit reached state steps site
      (le_max_right _ _) old temp (calls _ _ _ _ _ _ reached steps site)
  obtain ⟨items, keep⟩ :=
    pair copy site (le_max_right _ _) dataBlock temp oldItem grown
  have done := afterAppend prog env copy (deleteAt bias) readNext reached state steps site
    via grown keep
  obtain ⟨endAt, remaining⟩ := done.prior.suffix prog object low stack env.script away parse
  refine ⟨buf, fresh, ptr, dest, t, u, array, addr, v, reached, steps, site, state, old,
    dataBlock, temp, via, block, newItem, free, grown, items, done, endAt, ?_⟩
  obtain ⟨_, _, drop, count⟩ := Script.Token.read_consumes readNext
  rw [drop]
  exact remaining.drop (by omega)

end BtcLean.Impl.ISA.RV64.Eval.Payload
