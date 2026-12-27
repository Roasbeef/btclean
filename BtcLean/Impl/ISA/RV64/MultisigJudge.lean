import BtcLean.Impl.ISA.RV64.MultisigAsking
import BtcLean.Impl.ISA.RV64.MultisigDigest
import BtcLean.Impl.ISA.RV64.MultisigEmpty

/-!
  # The walk of btcd's RV64 opcodeCheckMultiSig compares a pair

  Checked claims:
  * From the encoding check of the key every run goes back to the head of the
    walk. The signature counts as matched if and only if the Script rule
    accepts it for the key and the script code.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Turn)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost total i j : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {script code : List UInt8} {start : Memory} {recs : List Word} {key sig : Item} {s : State}
  {method : UInt8} {l : List (Nat × Word)}

/-- A slice in the heap survives writes to the frame. -/
theorem kept_slice {m heap : Memory} {at_ : Word} {bytes : List UInt8} {off n more : Nat}
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (stored : Deletion.Stored at_ bytes m) (source : Source p H ⟨sp, depth, 648⟩ m at_ bytes.length)
    (spent : GoSpent H sp [(sp + word off, n)] more m heap) (fits : off + n ≤ 648) :
    Deletion.Stored at_ bytes heap ∧ Source p H ⟨sp, depth, 648⟩ heap at_ bytes.length := by
  refine ⟨fun i hi => (spent.kept _ (source.2.1.2 i hi) fun r one => ?_).trans (stored i hi),
    source.1, source.2.1.mono fun _ safe => safe.grown spent.grown, source.2.2⟩
  obtain rfl := List.mem_singleton.mp one
  exact h.paused.frame.held.off_high (source.2.2.2 i hi) fits

/-- The verdict decides if the signature counts as matched. -/
theorem Walked.compared
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost
      (passWords c keys sigs src cap code.length i j) s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase + 2218) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread) {good : Bool}
    (bit : s.regs 10 &&& 0xff = if good then 1 else 0) :
    CheckedArrives p s (Head p H I sp depth c flags start keys sigs recs src cap code cost
      (if good then i + 1 else i) (j + 1)) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc stack thread bit
  subst pc
  have first := turn.first
  have seat := env.seat h.paused.frame frame
  cases good with
  | true =>
    obtain ⟨u, path, pc3, g3, walk3, used3, mem3⟩ :=
      matched (r := r) seat stack (kept_of h.paused.words) bit
    rw [← mem3] at h
    have less : word (c.sigs.length - i) + -1 = word (c.sigs.length - (i + 1)) := by
      rw [show c.sigs.length - i = c.sigs.length - (i + 1) + 1 by omega, word_pred]
    rw [word_succ, less] at walk3
    obtain ⟨v, more, head⟩ := (h.pick rfl).back env frame pc3 (g3.trans thread) walk3 used3 first
      turn.second
    exact ⟨v, path.trans more, head⟩
  | false =>
    obtain ⟨u, path, pc3, g3, walk3, used3, mem3⟩ :=
      unmatched (r := r) seat stack (kept_of h.paused.words) bit
    rw [← mem3] at h
    obtain ⟨v, more, head⟩ := (h.pick rfl).back env frame pc3 (g3.trans thread) walk3 used3
      (Nat.le_of_lt first) turn.second
    exact ⟨v, path.trans more, head⟩

/-- The record of the base verifier is in the frame. -/
theorem Walked.fill
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost
      (holdWords c keys sigs src cap code.length i j key sig) s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase + 2110) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread) (size : s.regs 11 = 32 ∧ s.regs 12 = 32)
    {hash : BtcLean.Hash256} (stored : Deletion.Stored (s.regs 10) hash.val s.mem)
    (source : Source p H ⟨sp, depth, 648⟩ s.mem (s.regs 10) 32) :
    CheckedArrives p s (fun t => t.pc = btcdRV64CheckSignatureBase ∧
      t.regs 1 = btcdRV64OpCheckMultiSigBase + 2218 ∧ t.regs 2 = sp ∧ t.regs 27 = c.thread ∧
      t.regs 10 = readLE start (c.vm + 88) 8 ∧ t.regs 11 = sp + 416 ∧
      Walked p H I sp depth c flags start keys sigs recs src cap code cost
        (passWords c keys sigs src cap code.length i j) t.mem ∧
      FrameWords t.mem sp (recordWords key sig (s.regs 10)) ∧
      Deletion.Stored (s.regs 10) hash.val t.mem ∧
      Source p H ⟨sp, depth, 648⟩ t.mem (s.regs 10) 32) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc stack thread size stored source
  subst pc
  have words := h.paused.words
  obtain ⟨u, path, pc1, link1, sp1, g1, cache1, arg1, mem1⟩ := fillRecord (r := r)
    (kl := word key.bytes.length) (kc := word key.cap)
    (kp := key.ptr) (sl := word (sig.bytes.length - 1)) (sc := word sig.cap) (sq := sig.ptr)
    (env.seat h.paused.frame frame) stack (words.get rfl) (words.get rfl) (words.get rfl)
    (words.get rfl) (words.get rfl) (words.get rfl) (words.get rfl)
  rw [size.1, size.2] at mem1
  have h1 := h.puts (q := passWords c keys sigs src cap code.length i j) frame mem1 rfl rfl
  obtain ⟨_, spent1⟩ := h.paused.puts (n := 520)
    (q := passWords c keys sigs src cap code.length i j) frame mem1 rfl (by decide) rfl
  obtain ⟨stored1, source1⟩ := kept_slice h stored (by rw [hash.2]; exact source) spent1 (by decide)
  rw [hash.2] at source1
  have same : readLE m (c.vm + 88) 8 = readLE start (c.vm + 88) 8 :=
    h.paused.frame.read (env.fixed.1.field 88 8 (by decide))
  refine ⟨u, path, pc1, link1, sp1, g1.trans thread, cache1.trans same, arg1, h1, ?_, stored1,
    source1⟩
  rw [mem1]
  exact words.puts rfl

/-- The key and the signature parse. The verdict of the package decides. -/
theorem Walked.verify
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost
      (holdWords c keys sigs src cap code.length i j key sig) s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase + 2110) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread) (size : s.regs 11 = 32 ∧ s.regs 12 = 32)
    {hash : BtcLean.Hash256} (stored : Deletion.Stored (s.regs 10) hash.val s.mem)
    (source : Source p H ⟨sp, depth, 648⟩ s.mem (s.regs 10) 32)
    (parsed : key.bytes.length ≠ 32) (room : cost + V.fee ≤ H.room start)
    (checks : SigCache.Checks p lib H V) :
    Served p lib (Head p H I sp depth c flags start keys sigs recs src cap code
      (cost + V.fee) (if Secp256k1.Ecdsa.verifyEncoded false key.bytes sig.bytes.dropLast hash.val
        then i + 1 else i) (j + 1)) s := by
  refine .block (h.fill env frame pc stack thread size stored source)
    fun u ⟨pc1, link1, sp1, g1, cache1, arg1, h1, record, stored1, source1⟩ => ?_
  have price := h1.paused.grown.room
  refine (check_run env frame h1.paused.frame pc1 link1 (by decide) sp1 g1 cache1 arg1 record
    (env.key_at turn) parsed (env.sig_at turn) hash.2 stored1 source1 (by omega) checks).bind
    fun v ⟨pc2, sp2, g2, bit, spent2⟩ => ?_
  change Served p lib _ _
  have h2 := h1.call (top := 0) frame (spent2.wider (by simp) le_rfl) rfl (by decide)
  exact .block (h2.compared env frame turn pc2 sp2 g2 bit) fun w head => .done head

end BtcLean.Impl.ISA.RV64.Multisig
