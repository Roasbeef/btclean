import BtcLean.Impl.ISA.X86.LoopErrors
import BtcLean.Impl.ISA.X86.NextPublishAccess
import BtcLean.Impl.ISA.X86.ParseFailure
import BtcLean.Impl.ISA.X86.PayToHashParse

/-!
  # The frame of checkScriptParses and the tokenizer on x86-64

  When the tokenizer fails, it is in the middle of a call from
  checkScriptParses. This module treats the frames of both functions as one
  frame of 344 bytes. The runtime calls of the tokenizer happen at its lower end.

  Checked claims:
  * The search for the bad push changes only this frame and two argument slots.
  * Every script that does not parse leads to the call that joins the message.
    The return addresses and the receiver of the tokenizer are in the frame.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 storeLE DisjointRead Apart)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (PushFailure word record)

set_option maxRecDepth 32768

/-- The frames of checkScriptParses and the tokenizer together. -/
def wrongLayout : Layout := ⟨344, 16⟩

/-- The words of the frame that the way back needs: the receiver of the
tokenizer and the two return addresses. -/
def wrongWords (n back : Word) : Fields :=
  [(120, 8, n + word 224), (112, 8, btcdAMD64CheckScriptParsesBase + 328), (344, 8, back)]

variable {p : Permissions} {H : GoHeap} {depth d : Nat} {I : Word → Prop}
  {start m out : Memory} {s : State} {bytes : List UInt8} {n g : Word}

/-- The parser changes only the frame and two argument slots. -/
theorem wrong_changes (kept : Parse.CompleteFrame (n + word 112) m out) :
    Changes [(n + word 0, 344), (n + word 352, 16)] m out := by
  intro x out_
  have deep : 344 ≤ (x - (n + word 0)).toNat := out_ _ (.head _)
  have args : 16 ≤ (x - (n + word 352)).toNat := out_ _ (.tail _ (.head _))
  obtain ⟨t, small, rfl⟩ : ∃ t < 2 ^ 64, x = n + word t :=
    ⟨(x - n).toNat, (x - n).isLt, by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have gap (k : Nat) (le : k < 2 ^ 64) : (n + word t - (n + word k)).toNat =
      (t + (2 ^ 64 - k)) % 2 ^ 64 := by
    rw [word, word, show n + BitVec.ofNat 64 t - (n + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 t - BitVec.ofNat 64 k by bv_omega, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [gap _ (by decide)] at deep args
  by_cases own : t < 352
  · have link : out (n + word 112 + 232 + word (t - 344)) =
        m (n + word 112 + 232 + word (t - 344)) := by
      rw [← BtcLean.Impl.ISA.readLE_byte out _ (w := 8) le_rfl (by omega),
        ← BtcLean.Impl.ISA.readLE_byte m _ (w := 8) le_rfl (by omega), kept.1]
    have at_ : n + word 112 + 232 + word (t - 344) = n + word t := by
      rw [show (232 : Word) = word 232 from rfl, BitVec.add_assoc, BitVec.add_assoc]
      congr 1
      rw [word, word, word, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1
      omega
    rwa [at_] at link
  have away {b : Word} {k size : Nat} (at_ : b = n + word k) (fits : k + size ≤ 368)
      : DisjointRead b size (n + word t) 1 := by
    intro j lt
    obtain rfl : j = 0 := by omega
    rw [at_, show n + word t + BitVec.ofNat 64 0 = n + word t from BitVec.add_zero _,
      gap k (by omega)]
    omega
  have eq := kept.2 (n + word t) 1 (away (k := 112) rfl (by decide))
    (away (k := 104) (by simp only [word]; bv_omega) (by decide))
    (away (k := 72) (by simp only [word]; bv_omega) (by decide))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A row of the opcode table. -/
theorem opcode_row {P : Word → Prop} (rows : Span P btcdAMD64OpcodesBase (256 * 32)) (op : UInt8) :
    Span P (record btcdAMD64OpcodesBase op) 32 := by
  have small := op.toBitVec.isLt
  have index : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have place : record btcdAMD64OpcodesBase op =
      btcdAMD64OpcodesBase + BitVec.ofNat 64 (op.toBitVec.toNat * 32) := by
    rw [record, index, BitVec.ofNat_mul]
    rfl
  rw [place]
  exact rows.field _ 32 (by omega)

/-- The tokenizer spills three words and counts the opcode before it joins the
message. The tokenizer object is at offset `o` of the frame. -/
theorem spill_changes {r : Nat → Word} {fs : Word} {op : UInt8} {why : PushFailure} {t : State}
    {o : Nat} (h : Next.AtError r m fs op why t) (top : r 4 = n + word 112)
    (tok : r 0 = n + word o) :
    Changes [(n + word 104, 8), (n + word (o + 32), 4), (n + word 120, 8), (n + word 72, 8)] m
      t.mem ∧ readLE t.mem (n + word 120) 8 = n + word o := by
  have at_ : Next.frame (r 4) = n := by
    rw [top, Next.frame, word]
    bv_omega
  have back : r 4 - 8 = n + word 104 := by
    rw [top]
    simp only [word]
    bv_omega
  have count : r 0 + 32 = n + word (o + 32) := by
    rw [tok, BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have zero (x : Word) : x = x + BitVec.ofNat 64 0 := (BitVec.add_zero x).symm
  have early : Changes [(n + word 104, 8), (n + word (o + 32), 4), (n + word 120, 8),
      (n + word 72, 8)] m (store64 (Next.advanced r m) (n + 120) (r 0)) := by
    unfold Next.advanced store64
    rw [back, count]
    exact ((Changes.store (.head _) (off := 0) (by decide) (zero _) _ _).trans
      (Changes.store (.tail _ (.head _)) (off := 0) (by decide) (zero _) _ _)).trans
      (Changes.store (.tail _ (.tail _ (.head _))) (off := 0) (by decide) (zero _) _ _)
  have last (v : Word) (x : Memory) := Changes.store (width := 8)
      (rs := [(n + word 104, 8), (n + word (o + 32), 4),
    (n + word 120, 8), (n + word 72, 8)]) (.tail _ (.tail _ (.tail _ (.head _)))) (off := 0)
    (by decide) (zero _) x v
  have mem := h.2.1
  rw [at_] at mem
  rw [mem]
  have apart : DisjointRead (n + 72) 8 (n + 120) 8 := DisjointRead.atOffsets _ (by decide)
  cases why with
  | direct => exact ⟨early, (Btcd.RiscV.readLE_store64 _ _ _).trans tok⟩
  | header => exact ⟨early.trans (last _ _), (apart.read_store _ _).trans
      ((Btcd.RiscV.readLE_store64 _ _ _).trans tok)⟩
  | payload => exact ⟨early.trans (last _ _), (apart.read_store _ _).trans
      ((Btcd.RiscV.readLE_store64 _ _ _).trans tok)⟩

/-- A script that does not parse leads to the call that joins the message. -/
theorem wrong_reach
    (enter : GoEnter p H depth 24 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses I
      start s)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (user : Canonical p) (tables : Opcodes p I start) (deep : 344 + d ≤ depth) (some : 8 ≤ d)
    (r0 : s.regs 0 = 0) (r1 : s.regs 1 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (room : bytes.length ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 3) bytes.length)
    (stored : Stored (s.regs 3) bytes s.mem) (wrong : ¬Spend.Parses bytes)
    (place : s.regs 4 - word 344 = n) :
    Parse.CompleteAccess p (n + word 112) (s.regs 14) (s.regs 3) bytes ∧
    CheckedArrives p s fun u => ∃ m why op,
      Kept p H wrongLayout n (s.regs 14) d I start s.mem
        (wrongWords n (readLE s.mem (s.regs 4) 8)) 0 m ∧
      Enters btcdAMD64ConcatString4Base (Next.afterConcat why) n (s.regs 14) m u ∧
      Next.ConcatArgs m n (n + word 104) (s.regs 14) 0 0 op why u.regs := by
  have up : n + word 112 + word 232 = s.regs 4 := by
    rw [← place]
    simp only [word]
    bv_omega
  have access := parse_access (sp := n + word 112) (by rw [up]; exact enter.frame) (by omega)
    (by decide) user tables parser next (by rw [up]; exact source)
  refine ⟨access, ?_⟩
  have bound : (readLE start (s.regs 14 + 16) 8).toNat + depth ≤ (s.regs 4).toNat :=
    enter.frame.bound
  have guard : (readLE s.mem (s.regs 14 + 16) 8).toNat < (n + word 112).toNat := by
    rw [enter.frame.read enter.frame.guard.2.2,
      show n + word 112 = s.regs 4 - word 232 by rw [← up, BitVec.add_sub_cancel],
      StackArea.below_nat (by omega)]
    omega
  obtain ⟨initial, path, first, capacity, started⟩ :=
    Parse.startLoop (f := s.flags) (fs := s.fsBase) access (parser.now enter.frame)
      (next.now enter.frame) up.symm r0 r1 enter.run.low enter.run.high guard
      (tables.now enter.frame).2 stored (tables.now enter.frame).1
  have same : (⟨btcdAMD64CheckScriptParsesBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by
    rw [← enter.run.pc]
  rw [same] at path
  obtain ⟨_, ⟨pc, r, f, m1, fs⟩, search, kept, cap, i, index, ready, failed⟩ :=
    Parse.reach_failure access small room.1 room.2 0 initial first capacity (by simpa using wrong)
  dsimp only at kept cap
  obtain rfl : pc = _ := ready.1
  obtain rfl : fs = _ := ready.2.2.2.2.2.1
  have h := Parse.pushAccess access ready cap index small room.1 room.2
  obtain ⟨_, link, top, _, thread, _, low, high, tok, _, _, _, _, saved, _⟩ := ready
  dsimp only at link top thread low high tok saved
  have at_ : Next.frame (r 4) = n := by
    rw [top, Next.frame, word]
    bv_omega
  have k0 : Kept p H wrongLayout n (s.regs 14) d I start s.mem
      [(344, 8, readLE s.mem (s.regs 4) 8)] 0 s.mem := by
    rw [← place]
    exact Kept.opening enter deep (by decide)
  have name (o : Word) (fits : o.toNat + 8 ≤ 32) :
      UserSpan p.readable (record btcdAMD64OpcodesBase bytes[i] + o) 8 := by
    have := (opcode_row (tables.records.mono fun _ s => s.1) bytes[i]).field o.toNat 8 fits
    exact user.read (by simpa using this)
  obtain ⟨why, err, _, path2, atErr, call⟩ := Next.checked_concat h f s.fsBase (name 8 (by decide))
    (name 16 (by decide)) (by rw [at_]; exact k0.below user some) failed
  rw [at_, thread, low, high] at call
  have back : r 4 - 8 = n + word 104 := by
    rw [top]
    simp only [word]
    bv_omega
  rw [back] at call
  -- The memory at the call.
  have k1 := k0.wrote (rs := [(0, 344), (352, 16)]) (k := 0)
    ((wrong_changes started).trans (wrong_changes kept)) (by omega)
    (fun w mem => .inr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨(0, 344), .head _, .refl _⟩
      · exact ⟨(352, 16), .tail _ (.head _), .refl _⟩)) (by
        simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        decide) (by decide)
  have k2 : Kept p H wrongLayout n (s.regs 14) d I start s.mem
      [(112, 8, btcdAMD64CheckScriptParsesBase + 328), (344, 8, readLE s.mem (s.regs 4) 8)] 0
      m1 := { k1 with
    holds := k1.holds.cons link
    inside := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      decide }
  obtain ⟨fine, spill⟩ := spill_changes (o := 224) atErr top (tok.trans (by
    simp only [word]
    bv_omega))
  have k3 := k2.wrote (rs := [(104, 8), (256, 4), (120, 8), (72, 8)]) (k := 0) fine (by omega)
    (fun w mem => .inr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨(104, 8), by simp, .refl _⟩
      · exact ⟨(256, 4), by simp, .refl _⟩
      · exact ⟨(120, 8), by simp, .refl _⟩
      · exact ⟨(72, 8), by simp, .refl _⟩)) (by
        simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        decide) (by decide)
  refine arrives_bind (mid := (· = err)) ⟨by rw [enter.run.pc]; decide +kernel, _,
    (path.trans search).trans path2, rfl⟩ fun x same => ?_
  rw [same]
  refine arrives_mono call fun u ⟨pc, _, mem, args⟩ => ⟨err.mem, why, bytes[i], ?_, ?_, args⟩
  · exact { k3 with
      holds := k3.holds.cons spill
      inside := by
        simp only [wrongWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]
        decide }
  · exact ⟨⟨pc, args.1, args.2.2.1, args.2.2.2.1, args.2.2.2.2.1⟩, mem⟩

end BtcLean.Impl.ISA.X86.PayToHash
