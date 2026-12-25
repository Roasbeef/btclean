import BtcLean.Impl.ISA.RV64.KeyPathEnd
import BtcLean.Impl.ISA.RV64.KeyPathOpened
import BtcLean.Impl.ISA.RV64.KeyPathPushes
import BtcLean.Impl.ISA.RV64.ScriptHashEnd

/-!
  # Execute of btcd for a Taproot key spend on RV64

  Checked claims:
  * From the public entry of Execute, every run returns to the caller, and all
    inputs keep their values.
  * The error is nil exactly if checkSchnorrSignature of Script accepts the
    signature under the output key.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Tools Ended endRun firstRun)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m before : Memory}
  {old g vm pair main ra data cap wit : Word} {depth below e fee most cost : Nat} {t : State}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- The rule for the key spend. -/
def Accepts (ctx : SpendContext) (witness : List (List UInt8)) (key sig : List UInt8) : Prop :=
  ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()

/-- The engine at the end of the locking script still describes the spend. -/
theorem pushedTurn (h : KeyOpened p lib H I m old g vm pair main data cap wit depth below e fee most
      ctx witness key sig)
    (frame : GoFrame p H ⟨base old, depth, 392⟩ g I m t.mem)
    (world : World p H I t.mem old g vm pair main depth)
    (cached : writerAssert.Cached p H t.mem)
    (kept : ∀ off k, off + k ≤ 440 → off + k ≤ 152 ∨ 384 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
      readLE t.mem (vm + word off) k = readLE m (vm + word off) k)
    (index : readLE t.mem (vm + word 152) 8 = 1)
    (stack : NewEngine.SliceAt t.mem (vm + 288) main (word 2) 1003)
    (item : ∃ (buf : Word) (room : Nat),
      NewEngine.SliceAt t.mem (StackPush.slot main 1) buf (word key.length) (word room) ∧
      Span I buf key.length ∧ Span p.readable buf key.length ∧ Deletion.Stored buf key t.mem)
    (calls : SavedCalls t.mem (base old) vm ra)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old) (thread : t.regs 27 = g)
    (left : keyCost H fee (annex? witness) ≤ H.room t.mem) :
    Served p lib (fun u => ∃ o, KeyTurned p H ⟨base old, depth, 392⟩ g I vm o
      (keyCost H fee (annex? witness)) (Accepts ctx witness key sig) t.mem u) t := by
  obtain ⟨pc_, r, m1⟩ := t
  dsimp only at frame world cached kept index stack item calls pc top thread left
  subst pc
  obtain ⟨buf, room, last, mine, readable, view⟩ := item
  have tools := h.tools.after frame fun _ => id
  have now {b : Word × Array (BitVec 8)} (l : Linked p I m b) : Linked p I m1 b :=
    ⟨l.1, l.2.1, l.now frame⟩
  have fields := h.fields
  have get (off k : Nat) (fits : off + k ≤ 440 ∧ (off + k ≤ 152 ∨ 384 ≤ off)) :
      readLE m1 (vm + word off) k = readLE m (vm + word off) k := by
    exact kept off k fits.1 fits.2 (by omega)
  have cells : readLE m1 (vm + word 288) 8 = main ∧ readLE m1 (vm + word 296) 8 = 2 ∧
      readLE m1 (vm + word 304) 8 = 1003 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc] at stack
    exact stack
  have head : ∀ x, Head I vm x → m1 x = m x :=
    head_kept frame.same fun off k low high => get off k (by omega)
  have both : ∀ x, p.readable x ∧ Head I vm x → m1 x = m x := fun x h => head x h.2
  have row : TxRead.entry m1 (vm + 8 + 8) ctx.index = TxRead.entry m (vm + 8 + 8) ctx.index :=
    entry_kept both h.args.tx h.args.index.2
  have record : Span (fun x => p.readable x ∧ Head I vm x)
      (TxRead.entry m (vm + 8 + 8) ctx.index) 96 := h.args.tx.input _ h.args.index.2
  have table : readLE m1 (TxRead.entry m1 (vm + 8 + 8) ctx.index + 64) 8 = wit := by
    rw [row]
    exact (TxRead.Spans.keep both (record.field 64 8 (by decide))).trans h.table
  have some_ : 0 < witness.length := by rcases h.shape with one | ⟨two, -⟩ <;> omega
  have fit := passed_kept (heap := m1) (m := m) (vm := vm) (wit := wit)
    (fun off k part => get off k (by omega)) fun off fits =>
      frame.read ((h.rows.mono fun _ h => h.2).field off 8 (by omega))
  have active : readLE m1 (vm + word 0) 4 &&& 65536 ≠ 0 := by
    rw [get 0 4 (by decide)]
    exact h.active
  exact keyTurn (buf := buf) (icap := word room) (depth := depth) world.frame cached (now h.program)
    (now h.spends) (h.build.carry (fun _ => id) frame.same (by have := h.deep; omega)) world.engine
      h.aligned.1
    world.items h.aligned.2 h.apart h.deep (show 296 ≤ 392 by decide) tools.step tools.check
    tools.pop tools.nip top thread calls.2.2.1 index
    ((get 82 1 (by decide)).trans h.unmarked)
    ((get 424 8 (by decide)).trans fields.2.2.1)
    ((get 136 8 (by decide)).trans fields.2.1) cells last ⟨mine, readable⟩ view h.yes h.size
    ⟨by rw [get 392 8 (by decide)]; exact h.found.1, (get 400 8 (by decide)).trans h.found.2⟩
    ((get 384 8 (by decide)).trans h.version) active h.rows h.rowsAligned h.shape
    (h.args.kept head (fun _ => id) fit) table left

/-- Execute returns the verdict of the key spend. -/
theorem keyExecute (h : KeyOpened p lib H I m old g vm pair main data cap wit depth below e fee most
      ctx witness key sig) (even : ra &&& ~~~1 = ra)
    (space : H.charge 9 + H.charge 24 + keyCost H fee (annex? witness) ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (Leaves I m old g ra (Accepts ctx witness key sig)) t := by
  have valid : ScriptIndex 1 := by
    unfold ScriptIndex
    decide
  have w := h.world
  refine (h.steady.served (post := fun u => ∃ first, KeyPushed p H I m first old g vm pair main ra
      data cap 1 key depth (H.charge 9) u ∧ first = Execute.saved m (base old) vm ra) ?_
    (by rw [mem]; exact h.cached)).bind ?_
  · refine .block (firstRun (index := 1) w h.locking h.fields h.header h.plain h.callback h.fresh
      h.counters pc link top thread ptr mem) fun u0 first => ?_
    exact keyPushes w h.push h.aligned h.apart h.locking first.2 valid h.size (by omega)
      fun u done => .done ⟨_, done, first.1⟩
  rintro u1 ⟨⟨_, one, rfl⟩, cached1⟩
  have script1 := h.locking.rebase (J := I) one.frame.same fun _ => id
  have room1 := one.grown.room
  refine (h.steady.served (endRun h.boxes one.world (h.tools.after one.frame fun _ => id) script1
    (by simp [h.size]) (by decide) h.apart one.after (by omega)
    (post := Ended p H I u1.mem u1.mem old g vm pair main depth) fun _ done => .done done)
    cached1).bind ?_
  rintro u2 ⟨two, cached2⟩
  have room2 := two.grown.room
  have frame2 := one.frame.trans two.frame
  have calls : SavedCalls u2.mem (base old) vm ra := by
    obtain ⟨c0, c256, c264, c280, c288⟩ := one.after.calls
    exact ⟨(two.slots 0 (by decide)).trans c0, (two.slots 256 (by decide)).trans c256,
      (two.slots 264 (by decide)).trans c264, (two.slots 280 (by decide)).trans c280,
      (two.slots 288 (by decide)).trans c288⟩
  have w2 := two.world
  refine (pushedTurn h frame2 w2 cached2 ?_ ?_ ?_ ?_ calls two.pc two.stack two.thread
    (by omega)).bind ?_
  · intro off k fits a b
    refine (two.engine off k fits (by omega)).trans
      ((one.engine off k fits (by omega) b (by omega)).trans ?_)
    exact saved_framed m (base old) vm ra _ _
      ((separate (w.wide h.locking).clear).1.field off k fits)
  · exact (two.engine 152 8 (by decide) (by decide)).trans one.after.fields.1
  · have stack := one.after.header
    simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at stack ⊢
    exact ⟨(two.engine 288 8 (by decide) (by decide)).trans stack.1,
      (two.engine 296 8 (by decide) (by decide)).trans stack.2.1,
      (two.engine 304 8 (by decide) (by decide)).trans stack.2.2⟩
  · obtain ⟨buf, room, last, mine, readable, view⟩ := one.item
    have cell (off : Nat) (fits : off + 8 ≤ 24) :
        readLE u2.mem (StackPush.slot main 1 + word off) 8 =
          readLE u1.mem (StackPush.slot main 1 + word off) 8 := by
      have h := two.items (24 * 1 + off) 8 (by omega)
      rwa [show main + word (24 * 1 + off) = StackPush.slot main 1 + word off by
        rw [StackPush.slot, word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
    exact ⟨buf, room, ⟨(cell 0 (by decide)).trans last.1, (cell 8 (by decide)).trans last.2.1,
      (cell 16 (by decide)).trans last.2.2⟩, mine, readable, fun i hi =>
        (two.frame.same _ (mine.2 i hi)).trans (view i hi)⟩
  rintro u3 ⟨o, done⟩
  have frame3 := frame2.trans done.frame
  have script3 := h.locking.rebase (J := I) frame3.same fun _ => id
  have w3 := w2.after done.frame done.grown (h.locking.rebase (J := I) frame2.same fun _ => id)
  have tools3 := h.tools.after frame3 fun _ => id
  have calls3 : SavedCalls u3.mem (base old) vm ra := by
    obtain ⟨c0, c256, c264, c280, c288⟩ := calls
    have keep (off : Nat) (used : off = 0 ∨ 40 ≤ off) (fits : off + 8 ≤ 392) :=
      done.slot off used fits
    exact ⟨(keep 0 (by decide) (by decide)).trans c0, (keep 256 (by decide) (by decide)).trans c256,
      (keep 264 (by decide) (by decide)).trans c264, (keep 280 (by decide) (by decide)).trans c280,
      (keep 288 (by decide) (by decide)).trans c288⟩
  by_cases nil : u3.regs 10 = 0
  · refine Served.block (acceptEnd w3 tools3 script3 h.aligned.1 calls3 even done.index.1
    done.index.2
      done.object done.held (done.marked nil) done.pc done.stack done.thread nil) fun u4 last =>
        .done ?_
    exact ⟨last.1, last.2.1, last.2.2.1, last.2.2.2.1.trans
      (iff_of_true trivial (done.verdict.mp nil)), fun x mine =>
        (last.2.2.2.2 x mine).trans (frame3.same x mine)⟩
  · refine Served.block (rejectEnd w3 tools3 calls3 even done.pc done.stack done.thread nil) fun u4
    last =>
      .done ?_
    exact ⟨last.1, last.2.1, last.2.2.1, last.2.2.2.1.trans
      (iff_of_false id fun ok => nil (done.verdict.mpr ok)), fun x mine =>
        (last.2.2.2.2 x mine).trans (frame3.same x mine)⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
