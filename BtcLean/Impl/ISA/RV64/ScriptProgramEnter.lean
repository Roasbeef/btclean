import BtcLean.Impl.ISA.GoFrameRaise
import BtcLean.Impl.ISA.RV64.ProgramEntered
import BtcLean.Impl.ISA.RV64.ScriptHashCommit
import BtcLean.Impl.ISA.RV64.ScriptHashEnd
import BtcLean.Impl.ISA.RV64.ScriptHashInstall
import BtcLean.Impl.ISA.RV64.ScriptHashList
import BtcLean.Impl.ISA.RV64.ScriptProgramWitness
import BtcLean.Impl.ISA.RV64.SteadyCache

/-!
  # From the locking script of a P2WSH output to the witness script on RV64

  Checked claims:
  * After the pushes of a true program that is the hash of the last witness
    item, every run takes the stack from the witness and gets to the first
    opcode of that item.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (ProgramEntered)
open BtcLean.Impl.ISA.Tokenizer (word record)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {old g vm pair main ra ldata lcap wit cap prog q room rows input buf icap count : Word}
  {locking digest script : List UInt8} {t : State} {depth e n items ordinal opcount : Nat}
  {size : Nat → Nat}

/-- From the end of the locking script, every run gets to the witness
script. -/
theorem enterScript (boxes : Boxes p lib H) (verify : ScriptTools p lib H I t.mem e)
    (steady : SteadyCache p lib H) (cached : writerAssert.Cached p H t.mem)
    (w : World p H I t.mem old g vm pair main depth) (tools : Tools p I t.mem)
    (lock : ParseInput p I t.mem old g ldata lcap locking)
    (short : 0 < locking.length ∧ locking.length ≤ 10000)
    (after : PushAfter (Wide H I old) t.mem old vm main ra g ldata 1 locking
      locking.length lcap.toNat 2 ordinal opcount t)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 712 ≤ depth ∧ e + 384 ≤ depth)
    (tokenizer : readLE t.mem (base old + 248) 8 = vm + 176)
    (unmarked : readLE t.mem (vm + word 82) 1 = 0)
    (plain : readLE t.mem (vm + word 80) 2 = 0)
    (list : readLE t.mem (vm + word 128) 8 = pair ∧ readLE t.mem (vm + word 144) 8 = 2)
    (array : Span I pair 48 ∧ Span p.readable pair 48)
    (item : NewEngine.SliceAt t.mem (StackPush.slot main 1) buf (word digest.length) icap)
    (view : Span I buf digest.length ∧ Span p.readable buf digest.length ∧ Stored buf digest t.mem)
    (yes : Script.castToBool digest = true)
    (program : readLE t.mem (vm + word 392) 8 = prog ∧ readLE t.mem (vm + word 400) 8 = 32)
      (some_ : prog ≠ 0)
    (version : readLE t.mem (vm + word 384) 8 = 0) (length : digest.length = 32)
    (source : Span I prog 32 ∧ Span p.readable prog 32)
    (inputs : readLE t.mem (vm + word 16) 8 = rows ∧ readLE t.mem (vm + word 24) 8 = count)
    (chosen : readLE t.mem (vm + word 72) 8 = word n) (bound : (word n).toNat < count.toNat)
    (row : DataAccess p.readable (rows + word (8 * n)) 8 ∧ Span I (rows + word (8 * n)) 8)
    (at_ : readLE t.mem (rows + word (8 * n)) 8 = input)
    (fields : Span p.readable input 88 ∧ Span I input 88) (inputAligned : input.toNat % 8 = 0)
    (header : readLE t.mem (input + word 64) 8 = wit ∧ readLE t.mem (input + word 72) 8 = word
      (items + 1) ∧
      readLE t.mem (input + word 80) 8 = cap)
    (witness : Span I wit (24 * (items + 1)) ∧ Span p.readable wit (24 * (items + 1)) ∧ wit.toNat %
      8 = 0)
    (less : items ≤ 1000)
    (sizes : ∀ j, j < items → readLE t.mem (wit + word (24 * j) + 8) 8 = word (size j))
    (small : ∀ j, j < items → size j ≤ 520)
    (final : readLE t.mem (wit + word (24 * items)) 8 = q ∧
      readLE t.mem (wit + word (24 * items) + 8) 8 = word script.length ∧
      readLE t.mem (wit + word (24 * items) + 16) 8 = room)
    (some' : 0 < script.length ∧ script.length ≤ 10000)
    (parsed : ParseInput p I t.mem old g q room script)
    (view' : Span p.readable q script.length)
    (hash : ShaReply.argument t.mem prog 32 = Sha256.sha256 script)
    (left : H.charge 24 + scriptCost H items ≤ H.room t.mem) :
    Served p lib (fun u => ∃ heap arr, ProgramEntered p H I I t.mem heap old g vm arr main ra
      q room wit script items depth (H.charge 24 + scriptCost H items) u) t := by
  refine (steady.served (endRun boxes w tools lock short.2 (by decide) apart after (by omega)
    (post := Ended p H I t.mem t.mem old g vm pair main depth) fun _ ended => .done ended)
    cached).bind ?_
  rintro ⟨pc, r, m1⟩ ⟨⟨at_', top, thread, world, frame, grown, engine, cells, slots⟩, cached1⟩
  dsimp only at at_' top thread world frame grown engine cells slots cached1
  subst pc
  have tools1 := tools.after frame fun _ => id
  have read {b : Word} {k : Nat} (span : Span I b k) : readLE m1 b k = readLE t.mem b k :=
    frame.read span
  obtain ⟨f152, f136, f424, f360, f312, f328⟩ := after.fields
  obtain ⟨c0, c256, c264, c280, c288⟩ := after.calls
  have field (off k : Nat) (fits : off + k ≤ 440) (gap : off + k ≤ 160 ∨ 168 ≤ off) :=
    engine off k fits gap
  have stack := after.header
  simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at stack
  have cell (o : Nat) (fits : o + 8 ≤ 24) :
      readLE m1 (StackPush.slot main 1 + word o) 8 =
        readLE t.mem (StackPush.slot main 1 + word o) 8 := by
    have h := cells (24 * 1 + o) 8 (by omega)
    rwa [show main + word (24 * 1 + o) = StackPush.slot main 1 + word o by
      rw [StackPush.slot, word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  have room1 := grown.room
  have rows1 (j off : Nat) (le : j ≤ items) (fits : off + 8 ≤ 24) :
      readLE m1 (wit + word (24 * j) + word off) 8 =
        readLE t.mem (wit + word (24 * j) + word off) 8 := by
    have h := read (witness.1.field (24 * j + off) 8 (by omega))
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine turnScript (a := ⟨base old, depth, 392⟩) (n := n) (size := size) (pair := pair)
    (prog := prog) (q := q) (room := room) (script := script) (rows := rows) (input := input)
      (buf := buf) (icap := icap)
    (count := count) (cap := cap) (verify.carry (fun _ => id) frame.same) world.frame cached1
    world.engine aligned.1 world.items aligned.2 apart deep (show 296 ≤ 392 by decide) tools1.step
    tools1.check tools1.pop top thread ((slots 264 (by decide)).trans c264)
    ((field 152 8 (by decide) (by decide)).trans f152)
    ((field 82 1 (by decide) (by decide)).trans unmarked)
    ((field 80 2 (by decide) (by decide)).trans plain)
    ((field 424 8 (by decide) (by decide)).trans f424)
    ⟨(field 128 8 (by decide) (by decide)).trans list.1,
      (field 136 8 (by decide) (by decide)).trans f136,
      (field 144 8 (by decide) (by decide)).trans list.2⟩ array
    ⟨(field 288 8 (by decide) (by decide)).trans stack.1,
      (field 296 8 (by decide) (by decide)).trans stack.2.1,
      (field 304 8 (by decide) (by decide)).trans stack.2.2⟩
    ⟨(cell 0 (by decide)).trans item.1, (cell 8 (by decide)).trans item.2.1,
      (cell 16 (by decide)).trans item.2.2⟩ ⟨view.1, view.2.1⟩
    (fun i hi => (frame.same _ (view.1.2 i hi)).trans (view.2.2 i hi)) yes
    ⟨(field 392 8 (by decide) (by decide)).trans program.1,
      (field 400 8 (by decide) (by decide)).trans program.2⟩ some_
    ((field 384 8 (by decide) (by decide)).trans version) length source
    ⟨(field 16 8 (by decide) (by decide)).trans inputs.1,
      (field 24 8 (by decide) (by decide)).trans inputs.2⟩
    ((field 72 8 (by decide) (by decide)).trans chosen) bound row ((read row.2).trans at_) fields
    inputAligned
    ⟨(read (fields.2.field 64 8 (by decide))).trans header.1,
      (read (fields.2.field 72 8 (by decide))).trans header.2.1,
      (read (fields.2.field 80 8 (by decide))).trans header.2.2⟩ witness less
    (fun j lt => (rows1 j 8 (by omega) (by decide)).trans (sizes j lt)) small
    ⟨?_, (rows1 items 8 le_rfl (by decide)).trans final.2.1,
      (rows1 items 16 le_rfl (by decide)).trans final.2.2⟩ some' ⟨parsed.fits, parsed.limit⟩
    ⟨parsed.backing, view'⟩
    (fun i hi => (frame.same _ (parsed.backing.2 i hi)).trans (parsed.contents i hi)) parsed.valid
    ((frame.argument (len := 32) source.1).trans hash) (by omega) fun t2 arr turned => ?_
  · have h := rows1 items 0 le_rfl (by decide)
    simp only [word, BitVec.add_zero] at h final ⊢
    exact h.trans final.1
  -- The later memory. The new list becomes an input.
  have parsed1 := (parsed.rebase (J := I) frame.same fun _ => id).rebase (J := I)
    turned.frame.same fun _ => id
  have w2 := (world.after turned.frame turned.grown (parsed.rebase (J := I) frame.same
    fun _ => id)).list turned.list.1 (by decide) turned.list.2.2.2
  have w4 := w2.fix turned.list.1 turned.list.2.2 parsed1
  have script4 := parsed1.rebase (J := fun x => I x ∨ Inner arr 96 x) (fun _ _ => rfl)
    fun _ => .inl
  have slot (off : Nat) (h : off = 0 ∨ 40 ≤ off) (fits : off + 8 ≤ 392) :
      readLE t2.mem (base old + word off) 8 = readLE t.mem (base old + word off) 8 :=
    (turned.slot off h fits).trans (slots off fits)
  have fields2 (off k : Nat) (fits : off + k ≤ 440) (g1 : off + k ≤ 128 ∨ 176 ≤ off)
      (g2 : off + k ≤ 296 ∨ 304 ≤ off) (g3 : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE t2.mem (vm + word off) k = readLE t.mem (vm + word off) k :=
    (turned.field off k fits g1 g2 g3).trans (field off k fits (by omega))
  obtain ⟨pc, r2, m2⟩ := t2
  refine Served.block (installRun (a := ⟨base old, depth, 392⟩) (index := 2) (d := items)
    (ra := ra) (w4.wide script4)
    (script4.rebase (fun _ _ => rfl) fun _ mem => Wide.input mem)
    turned.loading rfl
    ((slot 248 (by omega) (by decide)).trans tokenizer)
    ⟨(slot 0 (by omega) (by decide)).trans c0, (slot 256 (by omega) (by decide)).trans c256,
      (slot 264 (by omega) (by decide)).trans c264, (slot 280 (by omega) (by decide)).trans c280,
      (slot 288 (by omega) (by decide)).trans c288⟩ ?_ ?_ turned.index.2.1 turned.index.2.2
    (by omega)) ?_
  · exact ⟨turned.index.1, turned.header.2.1,
      (fields2 424 8 (by decide) (by decide) (by decide) (by decide)).trans f424,
      (fields2 360 8 (by decide) (by decide) (by decide) (by decide)).trans f360,
      (fields2 312 1 (by decide) (by decide) (by decide) (by decide)).trans f312,
      (fields2 328 8 (by decide) (by decide) (by decide) (by decide)).trans f328⟩
  · simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨(fields2 288 8 (by decide) (by decide) (by decide) (by decide)).trans stack.1,
      turned.count, (fields2 304 8 (by decide) (by decide) (by decide) (by decide)).trans
        stack.2.2⟩
  rintro u ⟨ready, -, prior, sep, -, -, kept⟩
  refine .done ⟨m2, arr, fun _ => id,
    frame.trans turned.frame, grown.trans turned.grown, ?_, parsed1, fun j hj x mem => ?_,
    fun off k fits => fields2 off k (by omega) (by omega) (by omega) (by omega)⟩
  · refine ⟨w4, ready, w2.frame, ⟨fun _ => id, by omega⟩,
      ⟨(kept 128 8 (by decide) (by decide)).trans turned.header.1,
        (kept 136 8 (by decide) (by decide)).trans turned.header.2.1,
      sep.trans turned.header.2.2.2⟩, ⟨turned.list.1.read, turned.list.2.1, ?_⟩,
      fun j hj x mem => ?_, fun off k fits a b c => kept off k fits (by omega)⟩
    · simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd]
      exact turned.last
    · refine prior j hj x ?_
      fin_cases mem <;> decide
  · have span : Span I (wit + word (24 * j) + x) 8 := by
      have row := witness.1.field (24 * j) 24 (by omega)
      have le : x.toNat + 8 ≤ 24 := by fin_cases mem <;> decide
      simpa using row.field x.toNat 8 le
    exact (turned.placed j hj x mem).trans (read span)

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
