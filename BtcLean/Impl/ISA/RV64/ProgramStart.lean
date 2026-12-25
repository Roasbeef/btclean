import BtcLean.Impl.ISA.RV64.ExecuteProgramPushes
import BtcLean.Impl.ISA.RV64.ProgramEnter
import BtcLean.Impl.ISA.RV64.ProgramOpened
import BtcLean.Impl.ISA.RV64.ScriptHashFirst
import BtcLean.Impl.ISA.RV64.ScriptHashPayload
import BtcLean.Impl.ISA.RV64.ScriptHashServices

/-!
  # Execute up to the key hash script of a P2WPKH spend on RV64

  Checked claims:
  * From the entry of Execute, every run does the two pushes of the locking
    script and gets to the first opcode of the key hash script.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Services checkArea firstRun payload)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap prog room wit wcap txs sigPtr keyPtr : Word}
  {digest sig key : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {t : State}
  {depth e fee e' fee' k v sigCap keyCap items : Nat} {op : UInt8}

/-- The two pushes of the locking script are done. -/
def Pushed (p : Permissions) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (old g vm main ra data cap : Word) (op : UInt8) (digest : List UInt8) (u : State) : Prop :=
  PushAfter (Wide H I old) m old vm main ra g data 1 (0 :: op :: digest)
      (2 + digest.length) cap.toNat 2 1 0 u ∧
    PushItem p (Wide H I old) m old main data 1 1 cap.toNat ⟨op, digest⟩ u.mem ∧
    EngineKept vm (saved m (base old) vm ra) u.mem ∧
    readLE u.mem (base old + 248) 8 = vm + 176

/-- The locking script pushes its version and the program. -/
theorem programPushed
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v op items digest flags ctx) (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => Pushed p H I m old g vm main ra data cap op digest u ∧
      writerAssert.Cached p H u.mem) t := by
  have w := h.world
  have env := w.wide h.locking
  have valid : ScriptIndex 1 := by
    unfold ScriptIndex
    decide
  have wideScript := h.locking.rebase (J := Wide H I old) (heap := m)
    (fun _ _ => rfl) fun _ => Wide.input
  exact h.serves.steady.served
    (Served.block (firstRun (index := 1) w h.locking h.fields h.header h.version h.callback h.fresh
      h.counters pc link top thread ptr mem) fun u0 first =>
    Served.block (first.2.programPushes valid env wideScript h.hash range) fun u1 pushed =>
      .done (by unfold Pushed; exact first.1 ▸ pushed)) (by rw [mem]; exact h.cached)

/-- The witness program leads to the first opcode of the key hash script. -/
theorem programEntered (services : Services p lib H S V E e fee e' fee' k)
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v 0x14 2 digest flags ctx)
    (yes : Script.castToBool digest = true)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (space : H.charge 24 + verifyCost H ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => (∃ J heap arr o, ProgramEntered p H I J m heap old g vm arr main ra
      o 32 wit (Script.payToPubKeyHashScript digest) 2 depth (0 + (H.charge 24 + verifyCost H)) u) ∧
        writerAssert.Cached p H u.mem) t := by
  have w := h.world
  have env := w.wide h.locking
  have steady := h.serves.steady
  refine (programPushed h (by decide) pc link top thread ptr mem).bind ?_
  rintro u1 ⟨⟨after1, item1, kept1, saved1⟩, cached1⟩
  have twenty : digest.length = 20 := h.hash
  have len : (0 :: 0x14 :: digest).length = 2 + digest.length := by
    simp only [List.length_cons]
    omega
  obtain ⟨frame1, grown1, w1⟩ := w.stepped after1.kept h.locking
  have after2 : PushAfter (Wide H I old) u1.mem old vm main ra g data 1 (0 :: 0x14 :: digest)
      (0 :: 0x14 :: digest).length cap.toNat 2 1 0 u1 := by
    rw [len]
    exact after1.rebase
  have field1 (off n : Nat) (fits : off + n ≤ 440)
      (a : off + n ≤ 160 ∨ 168 ≤ off ∧ off + n ≤ 176 ∨ 264 ≤ off)
      (b : off + n ≤ 296 ∨ 304 ≤ off) (c : off + n ≤ 376 ∨ 384 ≤ off) :
      readLE u1.mem (vm + word off) n = readLE m (vm + word off) n :=
    (kept1 off n fits a b c).trans (saved_framed m (base old) vm ra _ _
      ((separate env.clear).1.field off n fits))
  have parsed : Script.Token.read 0x14 digest = some (⟨0x14, digest⟩, []) :=
    programToken h.hash (by decide)
  obtain ⟨buf, icap, slot1, mine, readable, view, -, -⟩ :=
    payload item1 h.locking (by simp) (by simpa using parsed)
  dsimp only at slot1 mine readable view
  -- The transaction.
  have spans := h.inputs.spans
  have inside : ctx.index < count m (txs + 8) := by
    have := h.inputs.valid
    rwa [← h.inputs.body, Spend.TxRead.body_inputs] at this
  have small : (word ctx.index).toNat ≤ ctx.index := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  have rowSpan := spans.ins.field (8 * ctx.index) 8 (by omega)
  have rowAligned : (readLE m (txs + 8) 8 + word (8 * ctx.index)).toNat % 8 = 0 := by
    have := h.inputs.aligned.ins
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have record := SavedStack.front (spans.input _ inside) (show 88 ≤ 96 by decide)
  have mineRow := rowSpan.mono fun _ far => far.live
  have mineRecord := record.mono fun _ far => far.live
  have copied (j : Fin 8) := (field1 (8 + 8 * j.val) 8 (by omega) (by omega) (by omega)
    (by omega)).trans (h.inputs.copied j)
  have left1 := grown1.room
  have deep := h.deep
  -- The witness program.
  have unmarked : readLE u1.mem (vm + word 82) 1 = 0 :=
    (field1 82 1 (by decide) (by decide) (by decide) (by decide)).trans h.unmarked
  have plain : readLE u1.mem (vm + word 80) 2 = 0 :=
    (field1 80 2 (by decide) (by decide) (by decide) (by decide)).trans h.version
  have listed : readLE u1.mem (vm + word 128) 8 = pair ∧ readLE u1.mem (vm + word 144) 8 = 2 :=
    ⟨(field1 128 8 (by decide) (by decide) (by decide) (by decide)).trans h.listed.1,
      (field1 144 8 (by decide) (by decide) (by decide) (by decide)).trans h.listed.2⟩
  have found : readLE u1.mem (vm + word 392) 8 = prog ∧ readLE u1.mem (vm + word 400) 8 = 20 ∧
      readLE u1.mem (vm + word 408) 8 = room :=
    ⟨(field1 392 8 (by decide) (by decide) (by decide) (by decide)).trans h.found.1,
      (field1 400 8 (by decide) (by decide) (by decide) (by decide)).trans h.found.2.1,
      (field1 408 8 (by decide) (by decide) (by decide) (by decide)).trans h.found.2.2⟩
  have some_ : prog ≠ 0 := fun zero => h.inputs.route.1.1 (h.found.1.trans zero)
  have version : readLE u1.mem (vm + word 384) 8 = 0 :=
    (field1 384 8 (by decide) (by decide) (by decide) (by decide)).trans h.inputs.route.1.2.1
  have bytes : Stored prog digest u1.mem := fun i hi =>
    (frame1.same _ (h.source.1.2 i (by have := h.hash; omega))).trans (h.source.2.2 i hi)
  have rows : readLE u1.mem (vm + word 16) 8 = readLE m (txs + 8) 8 ∧
      readLE u1.mem (vm + word 24) 8 = readLE m (txs + 8 + 8) 8 := by
    have second := copied 2
    refine ⟨copied 1, second.trans ?_⟩
    rw [BitVec.add_assoc]
    rfl
  have chosen : readLE u1.mem (vm + word 72) 8 = word ctx.index :=
    (field1 72 8 (by decide) (by decide) (by decide) (by decide)).trans h.inputs.index
  have row : readLE u1.mem (readLE m (txs + 8) 8 + word (8 * ctx.index)) 8 =
      entry m (txs + 8) ctx.index := frame1.read mineRow
  have header : readLE u1.mem (entry m (txs + 8) ctx.index + word 64) 8 = wit ∧
      readLE u1.mem (entry m (txs + 8) ctx.index + word 72) 8 = 2 ∧
      readLE u1.mem (entry m (txs + 8) ctx.index + word 80) 8 = wcap :=
    ⟨(frame1.read (mineRecord.field 64 8 (by decide))).trans h.held.1,
      (frame1.read (mineRecord.field 72 8 (by decide))).trans h.held.2.1,
      (frame1.read (mineRecord.field 80 8 (by decide))).trans h.held.2.2⟩
  have lengths : readLE u1.mem (wit + word 8) 8 = word sig.length ∧
      readLE u1.mem (wit + word 32) 8 = word key.length := by
    refine ⟨(frame1.read (h.witness.1.field 8 8 (by decide))).trans sigItem.2.1,
      (frame1.read (h.witness.1.field 32 8 (by decide))).trans ?_⟩
    have := keyItem.2.1
    rwa [BitVec.add_assoc] at this
  refine (steady.served (enterProgram services.boxes
    (h.program.carry (fun _ => id) frame1.same) steady cached1 w1
    (h.tools.after frame1 fun _ => id) (h.locking.rebase frame1.same fun _ => id)
    ⟨by simp, by omega⟩ after2 h.aligned h.apart ⟨by omega, by omega⟩ saved1
    unmarked plain listed h.list slot1
    ⟨mine, readable, fun i hi => (frame1.same _ (mine.2 i hi)).trans (view i hi)⟩ yes
    found some_ version h.hash ⟨h.source.1, h.source.2.1⟩ bytes rows chosen
    (small.trans_lt inside) ⟨⟨rowAligned, rowSpan.mono fun _ far => far.read⟩, mineRow⟩
    row ⟨record.mono fun _ far => far.read, mineRecord⟩ (h.inputs.aligned.input _ inside)
    header h.witness lengths sizes (by omega)) cached1).bind ?_
  rintro u2 ⟨⟨J, heap, arr, o, done⟩, cached2⟩
  refine .done ⟨⟨J, heap, arr, o, done.wide, frame1.trans done.frame, grown1.trans done.grown,
    done.entered, done.parsed, fun j hj x mem => ?_, fun off n fits =>
    (done.field off n fits).trans (field1 off n (by omega) (by omega) (by omega) (by omega))⟩,
    cached2⟩
  have row := h.witness.1.field (24 * j) 24 (by omega)
  refine (done.placed j hj x mem).trans (frame1.read ?_)
  fin_cases mem
  · simpa using row.field 0 8 (by decide)
  · exact row.field 8 8 (by decide)
  · exact row.field 16 8 (by decide)

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
