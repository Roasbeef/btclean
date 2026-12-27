import BtcLean.Impl.ISA.LoopArrivalNew
import BtcLean.Impl.ISA.RV64.EngineLateCaller
import BtcLean.Impl.ISA.RV64.EngineLateModel

/-!
  # NewEngine returns with its own hashes on RV64

  The caller of NewEngine passed a nil pointer for the cached hashes, and
  NewEngine found a witness program.

  Checked claims:
  * From its test for a witness program, NewEngine returns to its caller with the
    engine and a nil error. The engine points to new hashes and to a new table
    with all spent outputs.
  * The hashes are valid for the version 0 rules if a spent output is no Taproot
    output. They are valid for the Taproot rules if an input with a regular
    outpoint spends a Taproot output.
  * The heap and the stack are then ready for Execute.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room room' i count e fee most : Nat} {m : Memory} {r : Nat → Word}
  {old vm pair main alt script len cap method : Word} {sig pk : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {w : State} {hash : Bool} {g : Fin 4 → Word}
  {outs : List TxOut} {answer : OutPoint → Option TxOut}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- NewEngine has returned to its caller with the engine `vm`, and the hashes at `x` are its own.
The table at `q` has the spent outputs. The heap and the stack are ready for Execute, whose inputs
are in `J`. -/
structure ReturnedLate (p : Permissions) (H : GoHeap) (a : StackArea) (I J : Word → Prop)
    (room : Nat) (hash : Bool) (g : Fin 4 → Word) (vm pair main alt : Word) (r : Nat → Word)
    (m : Memory) (script len cap : Word) (outs : List TxOut) (most : Nat) (body : TxBody)
    (q x : Word) (t : State) : Prop where
  /-- The state for the caller. -/
  rested : Rested hash g I vm pair main alt r x m script len cap t
  /-- The heap and the stack. -/
  arrival : Arrival p H a (r 27) J vm pair main alt t.mem
  /-- The older inputs are inputs of Execute. -/
  wide : ∀ y, I y → J y
  /-- The heap that is left. -/
  left : room ≤ H.room t.mem
  /-- The pointer to the hashes is not nil. -/
  present : x ≠ 0
  /-- The hashes for version 0. -/
  hashes : ∀ out ∈ outs, ¬TapScript out.scriptPubKey.code.val →
    CachedHashes (ISA.Multisig.Seen p J) t.mem x body
  /-- The hashes for Taproot. -/
  taproot : ∀ (j : Nat) (input : TxIn) (out : TxOut), body.inputs.val[j]? = some input →
    outs[j]? = some out → TapScript out.scriptPubKey.code.val → ¬NullPoint input.prevout →
      ISA.Taproot.Hashed (ISA.Multisig.Seen p J) t.mem x body outs
  /-- The engine has the slice of the table. -/
  slice : readLE t.mem (vm + 104) 8 = q ∧ readLE t.mem (vm + 112) 8 = word outs.length
  /-- The table is aligned. -/
  lined : q.toNat % 8 = 0
  /-- It holds all spent outputs. -/
  rows : SpentTable (ISA.Multisig.Seen p J) t.mem q outs most

/-- From its test for a witness program, NewEngine computes the hashes and returns to its caller. -/
theorem EngineCaller.returns_late
    (h : EngineCaller p live I respond rest S V E H a room' m r old (pk := pk) at_ flags ctx)
    (L : HashesLate p lib live I respond H a room m r old script len cap outs e fee most method
      answer)
    (found : Reached hash g p live respond old vm pair main alt r m script len cap w) :
    Served p lib (fun t => ∃ q x J, ReturnedLate p H a I J room hash g vm pair main alt r m script
      len cap outs most ctx.tx.body q x t) w := by
  obtain ⟨arrival, enough⟩ := L.later _ _ _ _ _ _ _ found
  obtain ⟨mid, model, -, -, ⟨pc, top, thread, self, items, others, data⟩, ⟨tx, -⟩, program,
    fields⟩ := found
  have same := h.keeps data
  have separate := objects_separate data items others
  have F := arrival.frame
  have deep := L.deep
  have big := L.top
  -- The frame of NewEngine.
  have lower : a.sp - word 160 = old := by
    rw [h.area.1]
    simp only [word]
    bv_omega
  have shape : a.callee 160 (a.depth - 160) 296 = ⟨old, a.depth - 160, 296⟩ := by
    rw [StackArea.callee, lower]
  have f0 := F.callee (k := 160) (d := a.depth - 160) (top := 296) (by omega) (by omega) rfl
  have own := arrival.engine.callee F (k := 160) (d := a.depth - 160) (top := 296) (by omega)
    (by omega)
  rw [shape] at f0 own
  have saved := data.saved
  have count : TxRead.count w.mem (r 13 + 32) = TxRead.count m (r 13 + 32) := by
    have := h.spans.body fun x seen => same x seen.2
    rw [← TxRead.body_outputs, this, TxRead.body_outputs]
  have start : Late p H old (r 27) (a.depth - 160) I w.mem vm model (btcdRV64NewEngineBase + 1550)
      (lateFields vm (r 1) (r 9) (r 18) (r 13)) 0 w := by
    refine ⟨⟨pc, top, thread, f0, .refl, fun q mem => ?_, fun q mem => ?_,
      L.cached _ (by omega)⟩, own, data.bytes, .refl⟩
    · simp only [lateFields, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact data.vmSlot
      · exact saved.itab
      · exact saved.fetcher
      · exact saved.tx
      · exact saved.hashCache.trans L.nil
      · exact saved.link
    · simp only [lateFields, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have body : TxRead.body w.mem (r 13) = ctx.tx.body :=
    (h.spans.body fun x seen => same x seen.2).trans h.body.1.symm
  have now := L.supplies.now (F.earlier same)
  refine (lateRun now start (by omega) data.engine.2.2.1 self tx program h.link
    (by rw [count]; omega)).mono fun t ⟨q, x, D⟩ =>
    ⟨q, x, fun y => I y ∨ Loaned p H old (a.depth - 160) I w.mem t.mem y, ?_⟩
  rw [body, count] at D
  -- The same changes, as the caller sees them.
  have total : GoEffect p writerAssert H a.sp [(vm + word 96, 32)]
      (lateCost H fee outs.length (TxRead.count m (r 13 + 32))) w.mem t.mem := by
    refine F.lift (k := 160) (by omega) (lower ▸ D.total) fun q mem => ?_
    simp only [lateRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl ⟨8, by rw [lower], by change 8 + 32 ≤ 160; decide⟩
    · exact .inr ⟨_, .head _, .refl _⟩
  have away : ∀ y, 440 ≤ (y - vm).toNat → Outside [(vm + word 96, 32)] y := fun y far q mem => by
    obtain rfl := List.mem_singleton.mp mem
    have := y.isLt
    dsimp only
    rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨object, free⟩ := D.own _ (List.mem_singleton_self _)
  have after := arrival.lend total (fun y mem => away y (arrival.engine.apart y mem))
    (J := Loaned p H old (a.depth - 160) I w.mem t.mem) (fun y mem => mem.1.safe.live)
    fun y mem => mem.2
  have lent : ∀ y, p.readable y ∧ Hits (x, 256) y → ISA.Multisig.Seen p
      (fun y => I y ∨ Loaned p H old (a.depth - 160) I w.mem t.mem y) y := fun y ⟨read, hit⟩ => by
    obtain ⟨j, lt, rfl⟩ := hit.offset
    exact ⟨read, .inr ⟨⟨read, object.safe.2 j lt, object.off.2 j lt⟩, .inr (free j lt)⟩⟩
  have table (off v : Word) (fits : off.toNat + 8 ≤ 440)
      (eq : readLE (storeLE 8 (withOutputs model vm q (word outs.length) (word outs.length))
        (vm + 96) x) (vm + off) 8 = v) : readLE t.mem (vm + off) 8 = v :=
    (D.bytes.read off 8 fits).trans eq
  have pairs (off : Nat) (fits : off + 8 ≤ 48) :
      readLE t.mem (pair + word off) 8 = readLE w.mem (pair + word off) 8 :=
    total.read (arrival.list.safe.field off 8 fits) fun q mem i lt => by
      refine away _ ?_ q mem
      by_contra! inside
      refine (List.pairwise_cons.mp separate).1 _ (.head _) _ inside ?_
      have := hits_offset (a := pair) (n := 48) (i := off + i) (by omega)
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine ⟨⟨⟨D.run.1, D.run.2.1.trans h.top.symm, D.run.2.2⟩, D.engine, D.success, separate,
    ⟨data.engine.2.2.1, data.array.2.2.1, items.2.2.1, others.2.2.1⟩,
    ((fields q _ _).hashes x).same D.bytes, ?_, ?_, fun y mem => ?_⟩, after, fun _ => .inl, ?_,
    fun nil => ?_, fun out mem kind => (D.old out mem kind).now lent fun _ _ => rfl,
    fun j input out at_ one kind real => (D.new j input out at_ one kind real).kept fun y mem =>
      ⟨lent y mem, rfl⟩, ⟨table 104 q (by decide) ?_, table 112 _ (by decide) ?_⟩, D.lined,
    D.rows.kept fun y mem => ⟨⟨mem.1.read, .inr mem⟩, rfl⟩⟩
  · exact ⟨(pairs 0 (by decide)).trans data.unlocking.1,
      (pairs 8 (by decide)).trans data.unlocking.2.1,
      (pairs 16 (by decide)).trans data.unlocking.2.2⟩
  · have look (o : Word) (k : Nat) (eq : 24 + o = word (24 + k)) (fits : k + 8 ≤ 24) :
        readLE t.mem (pair + 24 + o) 8 = readLE w.mem (pair + 24 + o) 8 := by
      rw [BitVec.add_assoc, eq]
      exact pairs (24 + k) (by omega)
    exact ⟨(look 0 0 rfl (by decide)).trans data.locking.1,
      (look 8 8 rfl (by decide)).trans data.locking.2.1,
      (look 16 16 rfl (by decide)).trans data.locking.2.2⟩
  · exact (total.kept y (F.safe y mem) (away y (arrival.engine.apart y mem))).trans (same y mem)
  · have := total.grown.room
    omega
  · exact free 0 (by dsimp only; decide) (by simpa [nil, word] using H.nil w.mem)
  · simp (disch := decide) only [withOutputs, DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [withOutputs, DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.NewEngine
