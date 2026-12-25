import BtcLean.Impl.ISA.RV64.ProgramStart
import BtcLean.Impl.ISA.RV64.ScriptProgramEnter

/-!
  # Execute up to the witness script of a P2WSH spend on RV64

  Checked claims:
  * From the entry of Execute, every run does the two pushes of the locking
    script and gets to the first opcode of the witness script. The witness can
    have any number of items below the script.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Services payload)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (ProgramOpened ProgramEntered programPushed)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service}
  {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap prog room wit wcap txs q space : Word}
  {digest script : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {t : State}
  {depth e fee e' fee' k v items : Nat} {size : Nat → Nat}

/-- The witness program leads to the first opcode of the witness script. -/
theorem scriptEntered (tools : ScriptTools p lib H I m v)
  (services : Services p lib H S V E e fee e' fee' k)
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v 0x20 (items + 1) digest flags ctx)
    (yes : Script.castToBool digest = true)
    (less : items ≤ 1000)
    (sizes : ∀ j, j < items → readLE m (wit + word (24 * j) + 8) 8 = word (size j))
    (limits : ∀ j, j < items → size j ≤ 520)
    (final : readLE m (wit + word (24 * items)) 8 = q ∧
      readLE m (wit + word (24 * items) + 8) 8 = word script.length ∧
      readLE m (wit + word (24 * items) + 16) 8 = space)
    (some' : 0 < script.length ∧ script.length ≤ 10000)
    (parsed : ParseInput p I m old g q space script)
    (view : Span p.readable q script.length) (hash : Sha256.sha256 script = digest)
    (left : H.charge 24 + scriptCost H items ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => (∃ heap arr, ProgramEntered p H I I m heap old g vm arr main ra
      q space wit script items depth (0 + (H.charge 24 + scriptCost H items)) u) ∧
        writerAssert.Cached p H u.mem) t := by
  have w := h.world
  have env := w.wide h.locking
  have steady := h.serves.steady
  refine (programPushed h (by decide) pc link top thread ptr mem).bind ?_
  rintro u1 ⟨⟨after1, item1, kept1, saved1⟩, cached1⟩
  have thirty : digest.length = 32 := h.hash
  have len : (0 :: 0x20 :: digest).length = 2 + digest.length := by
    simp only [List.length_cons]
    omega
  obtain ⟨frame1, grown1, w1⟩ := w.stepped after1.kept h.locking
  have after2 : PushAfter (Wide H I old) u1.mem old vm main ra g data 1 (0 :: 0x20 :: digest)
      (0 :: 0x20 :: digest).length cap.toNat 2 1 0 u1 := by
    rw [len]
    exact after1.rebase
  have field1 (off n : Nat) (fits : off + n ≤ 440)
      (a : off + n ≤ 160 ∨ 168 ≤ off ∧ off + n ≤ 176 ∨ 264 ≤ off)
      (b : off + n ≤ 296 ∨ 304 ≤ off) (c : off + n ≤ 376 ∨ 384 ≤ off) :
      readLE u1.mem (vm + word off) n = readLE m (vm + word off) n :=
    (kept1 off n fits a b c).trans (saved_framed m (base old) vm ra _ _
      ((separate env.clear).1.field off n fits))
  have token : Script.Token.read 0x20 digest = some (⟨0x20, digest⟩, []) :=
    programToken h.hash (by decide)
  obtain ⟨buf, icap, slot1, mine, readable, bytes1, -, -⟩ :=
    payload item1 h.locking (by simp) (by simpa using token)
  dsimp only at slot1 mine readable bytes1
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
  have found : readLE u1.mem (vm + word 392) 8 = prog ∧ readLE u1.mem (vm + word 400) 8 = 32 :=
    ⟨(field1 392 8 (by decide) (by decide) (by decide) (by decide)).trans h.found.1,
      (field1 400 8 (by decide) (by decide) (by decide) (by decide)).trans h.found.2.1⟩
  have some_ : prog ≠ 0 := fun zero => h.inputs.route.1.1 (h.found.1.trans zero)
  have version : readLE u1.mem (vm + word 384) 8 = 0 :=
    (field1 384 8 (by decide) (by decide) (by decide) (by decide)).trans h.inputs.route.1.2.1
  have target : ShaReply.argument u1.mem prog 32 = Sha256.sha256 script :=
    (frame1.argument (len := 32) h.source.1).trans
      ((ShaReply.reads (by rw [thirty]; rfl) (by omega) h.source.2.2).trans hash.symm)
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
      readLE u1.mem (entry m (txs + 8) ctx.index + word 72) 8 = word (items + 1) ∧
      readLE u1.mem (entry m (txs + 8) ctx.index + word 80) 8 = wcap :=
    ⟨(frame1.read (mineRecord.field 64 8 (by decide))).trans h.held.1,
      (frame1.read (mineRecord.field 72 8 (by decide))).trans h.held.2.1,
      (frame1.read (mineRecord.field 80 8 (by decide))).trans h.held.2.2⟩
  have read1 (j off : Nat) (le : j ≤ items) (fits : off + 8 ≤ 24) :
      readLE u1.mem (wit + word (24 * j) + word off) 8 =
        readLE m (wit + word (24 * j) + word off) 8 := by
    have h := frame1.read (h.witness.1.field (24 * j + off) 8 (by omega))
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine (steady.served (enterScript services.boxes
    (tools.carry (fun _ => id) frame1.same) steady cached1 w1
    (h.tools.after frame1 fun _ => id) (h.locking.rebase frame1.same fun _ => id)
    ⟨by simp, by omega⟩ after2 h.aligned h.apart ⟨by omega, by omega⟩ saved1
    unmarked plain listed h.list slot1
    ⟨mine, readable, fun i hi => (frame1.same _ (mine.2 i hi)).trans (bytes1 i hi)⟩ yes
    found some_ version h.hash ⟨h.source.1, h.source.2.1⟩ rows chosen
    (small.trans_lt inside) ⟨⟨rowAligned, rowSpan.mono fun _ far => far.read⟩, mineRow⟩
    row ⟨record.mono fun _ far => far.read, mineRecord⟩ (h.inputs.aligned.input _ inside)
    header h.witness less
    (fun j lt => (read1 j 8 (by omega) (by decide)).trans (sizes j lt)) limits
    ⟨?_, (read1 items 8 le_rfl (by decide)).trans final.2.1,
      (read1 items 16 le_rfl (by decide)).trans final.2.2⟩ some'
    (parsed.rebase frame1.same fun _ => id) view target (by omega)) cached1).bind ?_
  · have h := read1 items 0 le_rfl (by decide)
    simp only [word, BitVec.add_zero] at h final ⊢
    exact h.trans final.1
  rintro u2 ⟨⟨heap, arr, done⟩, cached2⟩
  refine .done ⟨⟨heap, arr, done.wide, frame1.trans done.frame, grown1.trans done.grown,
    done.entered, done.parsed, fun j hj x mem => ?_, fun off n fits =>
    (done.field off n fits).trans (field1 off n (by omega) (by omega) (by omega) (by omega))⟩,
    cached2⟩
  have row := h.witness.1.field (24 * j) 24 (by omega)
  refine (done.placed j hj x mem).trans (frame1.read ?_)
  fin_cases mem
  · simpa using row.field 0 8 (by decide)
  · exact row.field 8 8 (by decide)
  · exact row.field 16 8 (by decide)

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
