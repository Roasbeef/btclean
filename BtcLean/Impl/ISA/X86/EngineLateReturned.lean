import BtcLean.Impl.ISA.X86.EngineCopied
import BtcLean.Impl.ISA.X86.EngineLateCaller
import BtcLean.Impl.ISA.X86.EngineLateModel
import BtcLean.Impl.ISA.X86.LoopArrivalGrown

/-!
  # NewEngine returns with its own hashes on x86-64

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

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt roots withObject)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Arrival)
open BtcLean.Script (SpendContext)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra vm pair main alt script len cap method : Word} {outs : List TxOut}
  {e fee most dear bulk : Nat}
  {answer : OutPoint → Option TxOut} {i count : Nat} {sig pk : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {s w : State} {hash : Bool} {g : ProgramWords} {sc : Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

/-- NewEngine has returned to its caller with the engine `vm`, and the hashes at `x` are its own.
The heap and the stack are ready for Execute, whose inputs are in `J`. -/
structure ReturnedLate (p : Permissions) (H : GoHeap) (a : StackArea) (I J : Word → Prop)
    (room : Nat) (hash : Bool) (vm pair main alt : Word) (r : Nat → Word) (m : Memory)
    (script len cap : Word) (g : ProgramWords) (outs : List TxOut) (most : Nat) (body : TxBody)
    (q x : Word) (t : State) : Prop where
  /-- The state for the caller. -/
  rested : Rested hash I vm pair main alt r x m script len cap t (some g) (q, word outs.length)
  /-- The heap and the stack. -/
  arrival : Arrival p H a (r 14) J vm pair main alt t.mem
  /-- The older inputs are inputs of Execute. -/
  wide : ∀ y, I y → J y
  /-- The heap that is left. -/
  left : room ≤ H.room t.mem
  /-- The pointer to the hashes is not nil. -/
  present : x ≠ 0
  /-- The hashes for version 0. -/
  hashes : ∀ out ∈ outs, ¬TapScript out.scriptPubKey.code.val →
    CachedHashes (Seen p J) t.mem x body
  /-- The hashes for Taproot. -/
  taproot : ∀ (j : Nat) (input : TxIn) (out : TxOut), body.inputs.val[j]? = some input →
    outs[j]? = some out → TapScript out.scriptPubKey.code.val → ¬NullPoint input.prevout →
      ISA.Taproot.Hashed (Seen p J) t.mem x body outs
  /-- The table of the spent outputs is aligned. -/
  lined : q.toNat % 8 = 0
  /-- It holds all outputs. -/
  rows : SpentTable (Seen p J) t.mem q outs most

/-- From its test for a witness program, NewEngine computes the hashes and returns to its caller. -/
theorem EngineBase.returns_late
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (L : HashesLate p lib live I respond H a room m r f old fs outs e fee most dear bulk method
      answer)
    (cached : ∀ heap, room ≤ H.room heap → writerAssert.Cached p H heap)
    (path : ViaStacks p live respond old fs vm pair main alt r f m s) (rest : Rest p respond s w)
    (ready : ReadyToLook (helped (some g) (closed hash m vm pair script len cap r main alt) vm)
      p live old fs vm pair m r script len cap main alt w) (program : g.ptr ≠ 0) :
    Served p lib (fun t => ∃ q x J, ReturnedLate p H a I J room hash vm pair main alt r m script len
      cap g outs most ctx.tx.body q x t) w := by
  obtain ⟨⟨pc, top, base, thread, -, low, high, self, items, others, data⟩, tx, -⟩ := ready
  have same := h.same data.kept
  obtain ⟨arrival, enough⟩ := L.later _ _ _ _ _ _ path rest same
  have separate := EngineBase.separate data items others
  have F := arrival.frame
  have deep := L.deep
  have big := L.top
  have link : readLE m (r 4) 8 = readLE m (old + 200) 8 := by rw [h.top]
  -- the frame of NewEngine
  have lower : a.sp - word 136 = old + 8 := by
    rw [h.area.1]
    simp only [word]
    bv_omega
  have shape : a.callee 136 (a.depth - 136) 288 = ⟨old + 8, a.depth - 136, 288⟩ := by
    rw [StackArea.callee, lower]
  have f0 := F.callee (k := 136) (d := a.depth - 136) (top := 288) (by omega) (by omega) rfl
  have own := arrival.engine.callee F (k := 136) (d := a.depth - 136) (top := 288) (by omega)
    (by omega)
  rw [shape] at f0 own
  have saved := data.saved
  have start : Late p H (old + 8) (r 14) (a.depth - 136) I w.mem vm
      (helped (some g) (closed hash m vm pair script len cap r main alt) vm)
      (Runs (btcdAMD64NewEngineBase + 2063) (old + 8) (r 14))
      (lateFields vm (r 5) (readLE m (old + 200) 8) (readLE m (old + 208#64) 8)
        (readLE m (old + 216#64) 8) (r 7)) 0 w := by
    refine ⟨⟨⟨pc, top, thread, low, high⟩, f0, .refl, fun q mem => ?_, fun q mem => ?_,
      cached _ (by omega)⟩, own, data.bytes, .refl⟩
    · have at_ (k : Nat) : old + 8 + word k = old + word (8 + k) := by
        rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
        rfl
      rw [at_]
      simp only [lateFields, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact data.vmSlot
      · exact saved.bp
      · exact saved.link
      · exact saved.itab
      · exact saved.fetcher
      · exact saved.tx
      · exact saved.hashCache.trans L.nil
    · simp only [lateFields, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have body : TxRead.body w.mem (r 7) = ctx.tx.body :=
    (h.spans.body fun x seen => same x seen.2).trans h.body.1.symm
  have count : TxRead.count w.mem (r 7 + 32) = TxRead.count m (r 7 + 32) := by
    rw [← TxRead.body_outputs, body, h.body.1, TxRead.body_outputs]
  have names : readLE (helped (some g) (closed hash m vm pair script len cap r main alt) vm)
      (vm + 392) 8 = g.ptr := by
    simp (disch := decide) only [helped, Option.elim_some, RV64.BuildWitness.stored,
      Scan.read_eight]
  refine (lateRun (L.supplies.now same) start (by omega) self tx (names ▸ program)
    (link ▸ h.link.1) (by rw [count]; omega)).mono fun t ⟨q, x, D⟩ =>
    ⟨q, x, fun y => I y ∨ Loaned p H (old + 8) (a.depth - 136) I w.mem t.mem y, ?_⟩
  rw [body, count] at D
  -- the same changes, seen from the caller
  have total : GoEffect p writerAssert H a.sp [(vm + word 96, 32)]
      (lateCost H fee dear outs.length (TxRead.count m (r 7 + 32))) w.mem t.mem := by
    refine F.lift (k := 136) (by omega) (lower ▸ D.late.total) fun q mem => ?_
    simp only [lateRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl ⟨0, by rw [lower], by change 0 + 32 ≤ 136; decide⟩
    · exact .inr ⟨_, .head _, .refl _⟩
  have away : ∀ y, 440 ≤ (y - vm).toNat → Outside [(vm + word 96, 32)] y := fun y far q mem => by
    obtain rfl := List.mem_singleton.mp mem
    have := y.isLt
    dsimp only
    rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨object, free⟩ := D.own _ (List.mem_singleton_self _)
  have new : New p H x 256 w.mem t.mem := .of_owned object free
  have after := arrival.lend total (fun y mem => away y (arrival.engine.apart y mem))
    (J := Loaned p H (old + 8) (a.depth - 136) I w.mem t.mem) (fun y mem => mem.1.safe.live)
    fun y mem => mem.2
  have lent : ∀ y, p.readable y ∧ Hits (x, 256) y →
      Seen p (fun y => I y ∨ Loaned p H (old + 8) (a.depth - 136) I w.mem t.mem y) y :=
    fun y ⟨read, hit⟩ => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact ⟨read, .inr ⟨⟨read, object.safe.2 i lt, object.off.2 i lt⟩, .inr (free i lt)⟩⟩
  have pairs (off : Nat) (fits : off + 8 ≤ 48) :
      readLE t.mem (pair + word off) 8 = readLE w.mem (pair + word off) 8 :=
    total.read (arrival.list.safe.field off 8 fits) fun q mem i lt => by
      refine away _ ?_ q mem
      by_contra! inside
      refine (List.pairwise_cons.mp separate).1 _ (.head _) _ inside ?_
      have := hits_offset (a := pair) (n := 48) (i := off + i) (by omega)
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine ⟨⟨D.run.pc.trans link.symm, ?_, D.run.thread, ⟨D.run.low, D.run.high⟩, D.engine, D.success,
    separate, ⟨data.engine.2.2.1, data.array.2.2.1, items.2.2.1, others.2.2.1⟩, ?_, ?_, ?_,
    fun y mem => ?_⟩, after, fun _ => .inl, ?_, new.ne_nil (by decide),
    fun out mem kind => (D.old out mem kind).now lent fun _ _ => rfl,
    fun j input out at_ one kind real => (D.new j input out at_ one kind real).kept fun y mem =>
      ⟨lent y mem, rfl⟩, D.lined, D.rows.kept fun y mem => ⟨⟨mem.1.read, .inr mem⟩, rfl⟩⟩
  · rw [D.run.stack, h.top]
    simp only [word]
    bv_omega
  · rw [BuiltBytes, ← late_model]
    exact D.late.bytes
  · exact ⟨(pairs 0 (by decide)).trans data.unlocking.1,
      (pairs 8 (by decide)).trans data.unlocking.2.1,
      (pairs 16 (by decide)).trans data.unlocking.2.2⟩
  · have at_ (o : Word) (k : Nat) (eq : 24 + o = word (24 + k)) :
        pair + 24 + o = pair + word (24 + k) := by rw [BitVec.add_assoc, eq]
    have look (o : Word) (k : Nat) (eq : 24 + o = word (24 + k)) (fits : k + 8 ≤ 24) :
        readLE t.mem (pair + 24 + o) 8 = readLE w.mem (pair + 24 + o) 8 := by
      rw [at_ o k eq]
      exact pairs (24 + k) (by omega)
    exact ⟨(look 0 0 rfl (by decide)).trans data.locking.1,
      (look 8 8 rfl (by decide)).trans data.locking.2.1,
      (look 16 16 rfl (by decide)).trans data.locking.2.2⟩
  · exact (total.kept y (F.safe y mem) (away y (arrival.engine.apart y mem))).trans (same y mem)
  · have := total.grown.room
    omega

end BtcLean.Impl.ISA.X86.NewEngine
