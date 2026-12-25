import BtcLean.Impl.ISA.RV64.ParseAny
import BtcLean.Impl.ISA.RV64.ScanReach

/-!
  # A call to ScriptHasOpSuccess for any script on RV64

  btcd looks for an OP_SUCCESS opcode in a tapscript before it checks that the
  script parses. For a script that ends inside a push the tokenizer builds an
  error, which the scanner does not report.

  Checked claims:
  * Every run returns, and the result is the verdict of the independent scan.
  * Apart from the heap, a run changes only the unused stack and the first
    bytes of the argument space.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.RV64.Loop BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Scan (Framed found)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (OpSuccessScan.scan)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m heap : Memory}
  {G : Ground} {lib : Library} {a : StackArea} {post : State → Prop}
  {r : Nat → Word} {data cap link g sp : Word} {bytes : List UInt8} {fee : Nat}

/-- The scanner changes only the two ranges. -/
theorem scanned_changes (low : 328 ≤ sp.toNat) (room : sp.toNat + 24 ≤ 2 ^ 64)
    (kept : Framed m heap (sp - word 208) 224) (link_ : readLE heap sp 8 = readLE m sp 8) :
    Changes (touched sp) m heap := by
  intro x out
  have deep := out _ (.head _)
  have args := out _ (.tail _ (.head _))
  have place := x.isLt
  have bound := sp.isLt
  dsimp only at deep args
  by_cases own : (x - sp).toNat < 8
  · have same := word_bytes link_ _ own
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel] at same
  have base (k : Nat) (le : k ≤ 328) : (sp - word k).toNat = sp.toNat - k :=
    StackArea.below_nat (by omega)
  rw [BitVec.toNat_sub, base 328 le_rfl] at deep
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at args
  rw [BitVec.toNat_sub] at own
  refine byte_same (kept x 1 fun i hi => ?_)
  obtain rfl : i = 0 := by omega
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x, BitVec.toNat_sub, base 208 (by omega)]
  omega

/-- The tokenizer's stores before a runtime call stay in the unused stack. -/
theorem scan_spilled (stack : r 2 = sp - word 104) (tok : r 10 = sp - word 104 + 16) :
    Changes (touched sp) m (Next.spilled r m) := by
  have link : Next.frame (r 2) = sp - word 328 + word 120 := by
    rw [stack, Next.frame]
    simp only [word, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have ordinal : r 10 + 32 = sp - word 328 + word 272 := by
    rw [tok]
    simp only [word, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have slot : Next.frame (r 2) + 112 = sp - word 328 + word 232 := by
    rw [stack, Next.frame]
    simp only [word, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  unfold Next.spilled Next.advanced
  exact ((Changes.store (.head _) (by decide) link _ _).trans
    (Changes.store (.head _) (by decide) ordinal _ _)).trans
    (Changes.store (.head _) (by decide) slot _ _)

/-- They spare the saved link of the scanner. -/
theorem scan_link {b : Word} (stack : r 2 = b) (tok : r 10 = b + 16) :
    readLE (Next.spilled r m) b 8 = readLE m b 8 := by
  have slot : Next.frame b + 112 = b + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  have zero : b + word 0 = b := BitVec.add_zero b
  have apart (off n : Nat) (gap : 8 ≤ off) (small : off + n ≤ 248) :
      DisjointRead (b + word off) n b 8 := by
    intro i hi
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  have low : DisjointRead (Next.frame b) 8 b 8 := by
    have := (Parse.below b).field 0 8 (by decide)
    rwa [show b + BitVec.ofNat 64 0 = b from zero] at this
  unfold Next.spilled Next.advanced
  rw [stack, tok, slot, show b + 16 + 32 = b + word 48 from BitVec.add_assoc _ _ _]
  exact ((apart 8 8 (by decide) (by decide)).read_store _ _).trans
    (((apart 48 4 (by decide) (by decide)).read_store _ _).trans (low.read_store _ _))

/-- The scanner can work below the frame of its caller. -/
theorem scanAccess (f : GoFrame p H a g I m m) (deep : 328 ≤ a.depth) (slots : 144 ≤ a.top)
    (scan : Linked p I m (btcdRV64ScanBase, btcdRV64Scan))
    (next : Linked p I m (btcdRV64NextBase, btcdRV64Next))
    (tables : Tables p I data bytes m) (table : ISA.Loop.OpTable p I btcdRV64OpcodesBase m)
    (flags : Span p.readable btcdRV64SuccessBase 256) (barrier : Span I btcdRV64Barrier 4)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (script : Span I data bytes.length) :
    Scan.Access p (a.sp - word 104) g data bytes := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have spill : Next.frame (a.sp - word 104) = a.sp - word 208 := by
    rw [Next.frame, word, word]
    bv_omega
  have big {b : Word} {k : Nat} (span : Span I b k) :
      DisjointRead (Next.frame (a.sp - word 104)) 224 b k := by
    rw [spill]
    exact belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have aligned := f.aligned
  have link : (Next.frame (a.sp - word 104)).toNat % 8 = 0 := by
    rw [spill, base 208 (by omega)]
    omega
  exact {
    scan := scan.1
    next := next.1
    read := f.held.low (k := 104) (n := 120) f.held.read (by omega) (by omega)
    write := f.held.low (k := 104) (n := 120) f.held.write (by omega) (by omega)
    aligned := by rw [base 104 (by omega)]; omega
    spill := ⟨link, by
      rw [spill]
      exact f.held.low (k := 208) (n := 8) f.held.write (by omega) (by omega)⟩
    reload := ⟨link, by
      rw [spill]
      exact f.held.low (k := 208) (n := 8) f.held.read (by omega) (by omega)⟩
    separate := belowFrame f.held (scan.2.1.mono f.off) (by omega) (by omega)
    code := big next.2.1
    tables := ⟨big script, big tables.slot, big tables.records, big tables.hits⟩
    guard := ⟨f.guard.1, f.guard.2.1⟩
    safe := big f.guard.2.2
    barrier := flag
    flag := big barrier
    lookup := tables.lookup
    opcode := fun op => ⟨by omega, front (table.read op) (by decide)⟩
    hit := fun op => ⟨by omega, by
      have small : op.toBitVec.toNat < 256 := op.toBitVec.isLt
      have one := flags.field op.toBitVec.toNat 1 (by omega)
      rwa [show BitVec.ofNat 64 op.toBitVec.toNat = op.toBitVec.zeroExtend 64 from
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth])] at one⟩ }

/-- The argument slots below the error value hold no input. -/
private theorem spares {u : Memory} (b : GoFrame G.p G.H ⟨sp, 0, 352⟩ G.g G.I G.start u) :
    ∀ x, G.I x → Outside [(sp + word 8, 96)] x := by
  intro x mem r one
  obtain rfl := List.mem_singleton.mp one
  exact b.spare (l := 8) (n := 96) (show 8 + 96 ≤ 352 by decide) x mem

/-- Every run of ScriptHasOpSuccess returns the verdict of the scan. -/
theorem scanRun (code : ParseCode G lib)
    (scan : Linked G.p G.I G.start (btcdRV64ScanBase, btcdRV64Scan))
    (flags : Span G.p.readable btcdRV64SuccessBase 256)
    (f : GoFrame G.p G.H a G.g G.I G.start G.start)
    (deep : 328 ≤ a.depth) (slots : 144 ≤ a.top) (tables : Tables G.p G.I data bytes G.start)
    (ret : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = a.sp) (thread : r 27 = G.g)
    (arg : r 10 = data) (len : r 11 = word bytes.length) (more : r 12 = cap)
    (script : Span G.I data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), G.start (data + word i) = bytes[i].toBitVec)
    (size : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap.toNat) (small : cap.toNat < 2 ^ 63)
    (pay : ∀ n ≤ 128, G.H.charge n + G.H.charge 24 ≤ fee) (rich : fee ≤ G.H.room G.start)
    (k : ∀ t : State, t.pc = link → t.regs 2 = a.sp → t.regs 27 = G.g →
      t.regs 10 = (if found bytes then 1 else 0) →
      GoSpent G.H a.sp [(a.sp + word 8, 16)] fee G.start t.mem → Served G.p lib post t) :
    Served G.p lib post ⟨btcdRV64ScanBase, r, G.start⟩ := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have access := scanAccess f deep slots scan code.next tables code.table flags code.barrier.1
    code.barrier.2.1 script
  have whole := (f.held.base f.held.read).1
  have top : a.sp - word 104 + 104 = a.sp := BitVec.sub_add_cancel _ (word 104)
  have spill : Next.frame (a.sp - word 104) = a.sp - word 208 := by
    rw [Next.frame, word, word]
    bv_omega
  rcases Scan.reachOrReturn (sp := a.sp - word 104) (r := r) (m := G.start) (bytes := bytes)
      (by rw [thread, arg]; exact access) scan.2.2 code.next.2.2 (stack.trans top.symm) len
      (by rw [ret]; exact even) (by
        rw [thread, base 104 (by omega)]
        have := f.bound
        omega) code.barrier.2.2 (fun i hi => by rw [arg]; exact contents i hi) tables.live size
      (by rw [more]; exact fits) (by rw [more]; exact small) with
    done | ⟨invalid, t1, run1, stop⟩
  · obtain ⟨before, t, run, -, final, ⟨back, -, sp5, g5, value, -, frame, -⟩, outer⟩ := done
    refine .block (post := fun t' => t' = t) ⟨_, run.tail final, rfl⟩ fun _ eq => ?_
    subst eq
    rw [spill] at frame
    rw [stack] at outer
    exact k _ (back.trans ret) (sp5.trans stack) (g5.trans thread) value
      ((touched_spent f deep (by omega) (scanned_changes (by omega) (by omega) frame
        outer)).weaken (Nat.zero_le _))
  obtain ⟨pc1, r1, m1⟩ := t1
  obtain ⟨at1, link1, top1, tok1, thread1, frame1, saved1, outer1, i, hi, input, failed⟩ := stop
  dsimp only at at1 link1 top1 tok1 thread1 frame1 saved1 outer1 input
  subst at1
  rw [thread] at thread1
  rw [arg] at input
  have access1 : Scan.Access G.p (a.sp - word 104) (r1 27) data bytes := by rwa [thread1]
  rw [spill] at frame1
  rw [top] at outer1
  have writes1 : Changes (touched a.sp) G.start m1 :=
    scanned_changes (by omega) (by omega) frame1 outer1
  have writes := writes1.trans (scan_spilled top1 tok1)
  have fr1 := (touched_spent f deep (by omega) writes1).frame f (touched_spare f (by omega))
  have spent2 := touched_spent f deep (by omega) writes
  have fr2 := spent2.frame f (touched_spare f (by omega))
  have h := access1.push link1 top1 tok1 (code.next.now fr1) (by
    rw [thread1, base 104 (by omega), fr1.read fr1.guard.2.2]
    have := f.bound
    omega) input hi size (by rw [more]; exact fits) (by rw [more]; exact small)
  have name (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
      DataAccess G.p.readable (record btcdRV64OpcodesBase bytes[i] + o) 8 :=
    Spend.rvSlot (code.table.read _) (record_lined code.table.lined) fits (by decide) even
  obtain ⟨why, reason, ⟨pc2, r2, m2⟩, run2, at2, mem2, args⟩ :=
    Next.checked_concat h failed (name 8 (by decide) (by decide)) (name 16 (by decide) (by decide))
      (code.jump.now fr1) code.jump.1
  dsimp only at at2 mem2 args
  subst at2 mem2
  refine .block (post := fun t => t = _) ⟨_, run1.trans run2, rfl⟩ fun _ eq => ?_
  subst eq
  have b2 : GoFrame G.p G.H ⟨a.sp - word 208, 0, 352⟩ G.g G.I G.start (Next.spilled r1 m1) :=
    fr2.callee (k := 208) (d := 0) (top := 352) (by omega) (by omega) rfl
  have link2 := h.saved
  have tok2 : readLE (Next.spilled r1 m1) (Next.frame (r1 2) + 112) 8 = r1 10 := by
    rw [Next.spilled]
    exact Btcd.RiscV.readLE_store64 _ _ _
  have at_ : Next.frame (r1 2) = a.sp - word 208 := by rw [top1, spill]
  rw [at_] at link2 tok2 args
  rw [thread1] at args
  have room2 := spent2.grown.room
  refine failedCalls code b2 (by rw [base 208 (by omega)]; omega) args pay (by omega)
    fun r5 m5 sp5 g5 spent5 => ?_
  have b5 := spent5.frame b2 (spares b2)
  have still (off : Nat) (fits : off + 8 ≤ 352) (gap : off + 8 ≤ 8 ∨ 104 ≤ off) :
      readLE m5 (a.sp - word 208 + word off) 8 =
        readLE (Next.spilled r1 m1) (a.sp - word 208 + word off) 8 :=
    spent5.read (b2.slot fits) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact b2.clear (off := off) (l := 8) (n := 96) (by omega) fits (show 8 + 96 ≤ 352 by decide)
  have link5 : readLE m5 (Next.frame (r1 2)) 8 = r1 1 := by
    rw [at_, ← link2, show a.sp - word 208 = a.sp - word 208 + word 0 from (BitVec.add_zero _).symm]
    exact still 0 (by decide) (by decide)
  have tok5 : readLE m5 (Next.frame (r1 2) + 112) 8 = r1 10 := by
    rw [at_, ← tok2]
    exact still 112 (by decide) (by decide)
  have off5 : readLE m5 btcdRV64Barrier 4 = 0 := (b5.read code.barrier.1).trans code.barrier.2.2
  have next5 := code.next.now b5
  have reload : DataAccess G.p.readable (Next.frame (r1 2) + 112) 8 := by
    rw [at_]
    exact b5.load (off := 112) (show 112 + 8 ≤ 352 by decide) (by decide)
  obtain ⟨before, ⟨pc6, r6, m6⟩, tail, dec, last, at6, ra6, sp6, g6, no6, mem6, err6⟩ :=
    Next.checked_publish_error r5 m5 why (r1 10) (r1 1) (r1 2) (by exact next5) h.entry.text
      h.entry.link reload h.write h.entry.aligned h.barrier h.text h.link.1.flip
      (sp5.trans at_.symm) link5 h.aligned tok5 h.flag off5
  dsimp only at at6 ra6 sp6 g6 no6 mem6 err6
  obtain rfl : pc6 = _ := at6.trans link1
  refine .block (post := fun t => t = _) ⟨_, tail.tail last, rfl⟩ fun _ eq => ?_
  subst eq
  have spent5' : GoSpent G.H a.sp [(a.sp + word 8, 16)] fee (Next.spilled r1 m1) m5 :=
    fr2.rise (k := 208) (by omega) spent5 fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact .inl ⟨8, rfl, show 8 + 96 ≤ 208 by decide⟩
  have fr5 := spent5'.frame fr2 (touched_spare f (by omega))
  have place : r1 10 = a.sp - word 88 := by
    rw [tok1, word, word]
    bv_omega
  have framed := Tokenizer.setError_framed m5 (r1 10) btcdRV64ErrorITabBase (r5 10)
  rw [← mem6] at framed
  have spent6 : GoSpent G.H a.sp [(a.sp + word 8, 16)] 0 m5 m6 :=
    .below fr5 (k := 88) (n := 88) (.framed (by rwa [place] at framed) (.head _)) (by omega)
      (by decide)
  have fr6 := spent6.frame fr5 (touched_spare f (by omega))
  have link6 : readLE m6 (a.sp - word 104) 8 = link := by
    rw [← ret, ← saved1, ← scan_link (m := m1) top1 tok1]
    refine (framed _ _ ?_).trans ?_
    · rw [tok1]
      simpa using (show DisjointRead (a.sp - word 104 + 16) 88 (a.sp - word 104 + 0) 8 from
        DisjointRead.atOffsets _ (by decide))
    · have same : a.sp - word 104 = a.sp - word 208 + word 104 := by
        rw [word, word]
        bv_omega
      rw [same]
      exact still 104 (by decide) (by decide)
  obtain ⟨pre, t, run, -, last7, at7, sp7, -, g7, value, mem7⟩ :=
    Scan.returnFalse (r := r6) access (scan.now fr6) (sp6.trans top1) link6 even no6
  refine .block (post := fun t' => t' = t) ⟨_, run.tail last7, rfl⟩ fun _ eq => ?_
  subst eq
  refine k _ at7 (sp7.trans top) (g7.trans (g6.trans g5)) (value.trans ?_) ?_
  · rw [found, invalid]
    rfl
  rw [mem7]
  exact ((spent2.trans spent5').trans spent6).weaken (by omega)

end BtcLean.Impl.ISA.RV64.ScriptHash
