import BtcLean.Impl.ISA.X86.PayToHashWrong
import BtcLean.Impl.ISA.X86.TreeScanFrame

/-!
  # A call to ScriptHasOpSuccess for any script on x86-64

  A tapscript can end inside a push. The tokenizer then joins a message and
  converts the error to an interface value. The scanner does not report this
  error. It returns false, and the caller finds the error in its next check.

  Checked claims:
  * Every run returns, and the result is the verdict of the independent scan.
  * It changes only the unused stack, two argument slots and the heap.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Scan (Framed found)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (PushFailure record word)
open BtcLean.Script (OpSuccessScan.scan OpSuccessScan.scan_eq_iff Token.read)
open PayToHash (opcode_row push_error spill_changes)

set_option maxRecDepth 32768

/-- The words of the frame that the way back needs: the receiver of the
tokenizer, the two return addresses and the saved frame pointer. -/
def scanWords (n bp back : Word) : Fields :=
  [(120, 8, n + word 128), (112, 8, btcdAMD64ScanBase + 95), (216, 8, bp), (224, 8, back)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d cost fee : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {bytes : List UInt8} {n g bp back data : Word}
  {why : PushFailure}

/-- A script with a truncated push before the first OP_SUCCESS leads to the call
that joins the message. -/
theorem scan_reach
    (enter : GoEnter p H depth 24 btcdAMD64ScanBase btcdAMD64Scan I start s)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (scan : Linked p I start (btcdAMD64ScanBase, btcdAMD64Scan))
    (user : Canonical p) (tables : Opcodes p I start) (deep : 224 + d ≤ depth) (some : 8 ≤ d)
    (r3 : s.regs 3 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (room : bytes.length ≤ (s.regs 1).toNat ∧ (s.regs 1).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 0) bytes.length)
    (stored : Stored (s.regs 0) bytes s.mem) (wrong : OpSuccessScan.scan bytes = .malformed)
    (place : s.regs 4 - word 224 = n) :
    Scan.Access p (n + word 120) (s.regs 14) (s.regs 0) bytes ∧
    CheckedArrives p s fun u => ∃ m why op,
      Kept p H scanLayout n (s.regs 14) d I start s.mem
        (scanWords n (s.regs 5) (readLE s.mem (s.regs 4) 8)) 0 m ∧
      Enters btcdAMD64ConcatString4Base (Next.afterConcat why) n (s.regs 14) m u ∧
      Next.ConcatArgs m n (n + word 104) (s.regs 14) 0 0 op why u.regs := by
  have up : n + word 224 = s.regs 4 := by rw [← place, BitVec.sub_add_cancel]
  have frame : Scan.frame (s.regs 4) = n + word 120 := by
    rw [← up, Scan.frame]
    simp only [word]
    bv_omega
  have caller : GoFrame p H ⟨n + word 224, depth, 24⟩ (s.regs 14) I start s.mem := by
    rw [up]
    exact enter.frame
  have access := scan_access caller (by omega) (by decide) user tables scan next
    (by rw [up]; exact source)
  refine ⟨access, ?_⟩
  have guard := scan_guard caller (by omega)
  have initial := Scan.initial (f := s.flags) (fs := s.fsBase) (by rw [frame]; exact access)
    (scan.now enter.frame) (by
      have bound : (readLE start (s.regs 14 + 16) 8).toNat + depth ≤ (s.regs 4).toNat :=
        enter.frame.bound
      rw [enter.frame.read enter.frame.guard.2.2]
      omega) enter.run.low enter.run.high r3 (tables.now enter.frame).2 stored
    (tables.now enter.frame).1
  have same : (⟨btcdAMD64ScanBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by
    rw [← enter.run.pc]
  rw [same, frame] at initial
  obtain ⟨suffix, tokens, stop⟩ := (OpSuccessScan.scan_eq_iff bytes _).mp wrong
  obtain ⟨r, f, heap, pos, path, top, tok, thread, low, high, kept, saved, link, _, rfl, input⟩ :=
    Scan.reach_suffix access (scan.now enter.frame) (next.now enter.frame) guard enter.canonical
      small room.1 room.2 initial tokens
  have lt : pos < bytes.length := by
    by_contra bad
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt bad)] at stop
    exact stop
  rw [List.drop_eq_getElem_cons lt] at stop
  have failed : Token.read bytes[pos] (bytes.drop (pos + 1)) = none := stop
  have low_ : n + word 120 - 8 = n + word 112 := by simp only [word]; bv_omega
  have top' : r 4 = n + word 112 := top.trans low_
  have tok' : r 0 = n + word 128 := tok.trans (by simp only [word]; bv_omega)
  have k0 : Kept p H scanLayout n (s.regs 14) d I start s.mem
      [(224, 8, readLE s.mem (s.regs 4) 8)] 0 s.mem := by
    rw [← place]
    exact Kept.opening enter deep (by decide)
  have link' : readLE heap (n + word 224) 8 = readLE s.mem (s.regs 4) 8 := by
    rw [← link]
    congr 1
    simp only [word]
    bv_omega
  -- The memory at the call of the tokenizer.
  have k1 := k0.wrote (rs := [(0, 224), (232, 8)]) (k := 8)
    (scan_changes kept (by rw [link', up])) some scan_places (by
      simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      decide) (by decide)
  have k2 : Kept p H scanLayout n (s.regs 14) d I start s.mem
      [(216, 8, s.regs 5), (224, 8, readLE s.mem (s.regs 4) 8)] 0 heap := { k1 with
    holds := k1.holds.cons (by
      rw [← saved]
      dsimp only
      congr 1
      simp only [word]
      bv_omega)
    inside := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      decide }
  have mem_ : Scan.pushedMemory (n + word 120) heap =
      store64 heap (n + word 112) (btcdAMD64ScanBase + 95) := by
    rw [Scan.pushedMemory, low_]
  have k3 := k2.wrote (rs := [(112, 8)]) (k := 0)
    (heap := Scan.pushedMemory (n + word 120) heap) (ws := [(n + word 112, 8)])
    (by
      rw [mem_]
      exact Changes.store (.head _) (off := 0) (by decide) (BitVec.add_zero _).symm _ _)
    (by omega) (fun w one => .inr ⟨(112, 8), .head _, by
      obtain rfl := List.mem_singleton.mp one
      exact .refl _⟩) (by
        simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        decide) (by decide)
  have k4 : Kept p H scanLayout n (s.regs 14) d I start s.mem
      [(112, 8, btcdAMD64ScanBase + 95), (216, 8, s.regs 5),
        (224, 8, readLE s.mem (s.regs 4) 8)] 0 (Scan.pushedMemory (n + word 120) heap) := { k3 with
    holds := k3.holds.cons (by
      rw [mem_]
      exact Btcd.RiscV.readLE_store64 _ _ _)
    inside := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      decide }
  have h := access.push top tok thread low high (next.now k4.frame) (access.room kept guard)
    (Btcd.RiscV.readLE_store64 _ _ _) (access.pushed input) lt small room.1 room.2
  have at_ : Next.frame (r 4) = n := by
    rw [top', Next.frame, word]
    bv_omega
  have name (o : Word) (fits : o.toNat + 8 ≤ 32) :
      UserSpan p.readable (record btcdAMD64OpcodesBase bytes[pos] + o) 8 := by
    have := (opcode_row (tables.records.mono fun _ s => s.1) bytes[pos]).field o.toNat 8 fits
    exact user.read (by simpa using this)
  obtain ⟨why, err, _, path2, atErr, call⟩ := Next.checked_concat h f s.fsBase (name 8 (by decide))
    (name 16 (by decide)) (by rw [at_]; exact k0.below user some) failed
  rw [at_, thread, low, high] at call
  have back : r 4 - 8 = n + word 104 := by
    rw [top']
    simp only [word]
    bv_omega
  rw [back] at call
  obtain ⟨fine, spill⟩ := spill_changes (o := 128) atErr top' tok'
  have k5 := k4.wrote (rs := [(104, 8), (160, 4), (120, 8), (72, 8)]) (k := 0) fine (by omega)
    (fun w mem => .inr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨(104, 8), by simp, .refl _⟩
      · exact ⟨(160, 4), by simp, .refl _⟩
      · exact ⟨(120, 8), by simp, .refl _⟩
      · exact ⟨(72, 8), by simp, .refl _⟩)) (by
        simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        decide) (by decide)
  refine arrives_bind (mid := (· = err)) ⟨by rw [enter.run.pc]; decide +kernel, _,
    path.trans path2, rfl⟩ fun x same => ?_
  rw [same]
  refine arrives_mono call fun u ⟨pc, _, mem, args⟩ => ⟨err.mem, why, bytes[pos], ?_, ?_, args⟩
  · exact { k5 with
      holds := k5.holds.cons spill
      inside := by
        simp only [scanWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]
        decide }
  · exact ⟨⟨pc, args.1, args.2.2.1, args.2.2.2.1, args.2.2.2.2.1⟩, mem⟩

/-- The tokenizer returns the error to the scanner, and the scanner returns
false to its caller. -/
theorem scan_back (user : Canonical p) (tables : Opcodes p I start)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (scan : Linked p I start (btcdAMD64ScanBase, btcdAMD64Scan))
    (access : Scan.Access p (n + word 120) g data bytes) (canonical : back.toNat < 2 ^ 47)
    (k : Kept p H scanLayout n g depth I start first (scanWords n bp back) cost s.mem)
    (run : Runs (Next.afterBox why) n g s) :
    CheckedArrives p s fun t => Runs back (n + word 232) g t ∧ t.regs 0 = 0 ∧
      Kept p H scanLayout n g depth I start first [] cost t.mem := by
  obtain ⟨pc, r, f, m, fs⟩ := s
  obtain rfl : pc = _ := run.pc
  have top : r 4 = n := run.stack
  dsimp only at k
  have at_ : Next.frame (n + word 112) = n := by
    rw [Next.frame, word]
    bv_omega
  have low : n + word 112 - 8 = n + word 104 := by simp only [word]; bv_omega
  have write := k.grant user 128 88 (by decide)
  have gone : DisjointRead (n + word 128) 88 btcdAMD64NextBase btcdAMD64Next.size :=
    k.frame.held.apart (off := 128) (next.2.1.mono k.frame.off) (show 128 + 88 ≤ 248 by decide)
  have flag : DisjointRead (n + word 128) 88 btcdAMD64Barrier 4 :=
    k.frame.held.apart (off := 128) ((tables.barrier.mono fun _ h => h.2).mono k.frame.off)
      (show 128 + 88 ≤ 248 by decide)
  refine arrives_bind (Returns.arrives (Next.checked_publish_error r f m fs why (n + word 128)
    (btcdAMD64ScanBase + 95) (n + word 112) (readLE m (n + word 104) 8)
    (next.now k.frame) next.1 write gone (by rw [low]; exact k.get user 104 8 (by decide))
    (k.get user 112 8 (by decide)) (by decide +kernel)
    (by rw [low]; exact DisjointRead.atOffsets _ (by decide))
    (DisjointRead.atOffsets _ (by decide)) (top.trans at_.symm) (by rw [low])
    (k.holds (112, 8, _) (.tail _ (.head _)))
    (by rw [at_]; exact k.holds (120, 8, _) (.head _)) flag
    (by rw [at_]; exact k.get user 120 8 (by decide))
    (user.read (tables.barrier.mono fun _ h => h.1)) (tables.now k.frame).2))
    fun ⟨pc, r', f', m', fs'⟩ ⟨pc_, sp, _, thread, _, lo, hi, no, mem, _⟩ => ?_
  dsimp only at pc_ sp thread lo hi no mem
  obtain rfl := pc_
  have k2 := k.wrote (rs := [(128, 88)]) (k := 0) (heap := m') (ws := [(n + word 128, 88)])
    (by rw [mem]; exact .framed (Tokenizer.setError_framed _ _ _ _) (.head _)) (by omega)
    (fun w one => .inr ⟨(128, 88), .head _, by
      obtain rfl := List.mem_singleton.mp one
      exact .refl _⟩) (by
        simp only [Avoid, scanWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]
        decide) (by decide)
  have link : readLE m' (n + word 120 + 104) 8 = back := by
    rw [show n + word 120 + 104 = n + word 224 by simp only [word]; bv_omega]
    exact k2.holds (224, 8, back) (.tail _ (.tail _ (.tail _ (.head _))))
  have saved : readLE m' (n + word 120 + 96) 8 = bp := by
    rw [show n + word 120 + 96 = n + word 216 by simp only [word]; bv_omega]
    exact k2.holds (216, 8, bp) (.tail _ (.tail _ (.head _)))
  refine arrives_mono (Returns.arrives (Scan.returnFalse (f := f') (fs := fs') access
    (scan.now k2.frame) (sp.trans (by simp only [word]; bv_omega)) saved link canonical
    (lo.trans run.low) (hi.trans run.high) no)) fun t ⟨⟨pc, sp', _, thread', _, value, same⟩, lo',
      hi'⟩ => ?_
  refine ⟨⟨pc, sp'.trans (by simp only [word]; bv_omega), (thread'.trans thread).trans run.thread,
    lo', hi'⟩, value, ?_⟩
  rw [same]
  exact k2.forget nofun

/-- Every run of ScriptHasOpSuccess returns the verdict of the scan. -/
theorem scan_run (errors : Loop.ErrorCode p lib H d I start)
    (enter : GoEnter p H depth 24 btcdAMD64ScanBase btcdAMD64Scan I start s)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (scan : Linked p I start (btcdAMD64ScanBase, btcdAMD64Scan))
    (user : Canonical p) (tables : Opcodes p I start) (deep : 232 + d ≤ depth)
    (r3 : s.regs 3 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (room : bytes.length ≤ (s.regs 1).toNat ∧ (s.regs 1).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 0) bytes.length)
    (stored : Stored (s.regs 0) bytes s.mem)
    (pay : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee) (rich : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = (if found bytes then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] fee s.mem t.mem) s := by
  by_cases valid : OpSuccessScan.scan bytes = .malformed
  swap
  · exact .block (scan_whole enter next scan user tables (by omega) r3 small room source stored
      valid) fun t ⟨back, value, effect⟩ => .done ⟨back, value, effect.weaken (Nat.zero_le _)⟩
  obtain ⟨access, reach⟩ := scan_reach (d := 8 + d) enter next scan user tables (by omega)
    (by omega) r3 small room source stored valid rfl
  refine .block reach fun u ⟨m, why, op, k, at_, args⟩ => ?_
  refine push_error errors user next tables le_rfl (by decide) (by
    simp only [scanWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide) k at_ args pay rich fun t run k => ?_
  refine .block (scan_back user tables next scan access enter.canonical k run)
    fun v ⟨run, value, k⟩ => .done ⟨⟨run.pc, run.stack.trans ?_, run.thread, run.low, run.high⟩,
      value.trans (by rw [found, valid]; rfl), Kept.close enter k (by change 224 ≤ depth; omega)⟩
  simp only [word]
  bv_omega

end BtcLean.Impl.ISA.X86.WitnessTree
