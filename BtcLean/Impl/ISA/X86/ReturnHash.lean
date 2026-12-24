import BtcLean.Impl.ISA.X86.FrameMove

/-!
  # The return of a hash in the frame on x86-64

  Three functions of the commitment check end in the same way. They copy a hash
  of 32 bytes from a heap object to their frame and from there to the result
  area of their caller, and they return. Only the offsets and one register
  differ, so one tactic runs the last block of each function.

  Checked claims:
  * The tactic closes a goal only with a proof that the kernel checks.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Run the last block of a function that returns the hash at RAX. The numbers
are the offsets of the copy, of the result and of the return address, and the
size of the frame. -/
macro "return_hash " s:ident sp:ident user:ident code:ident h:ident own:ident canonical:ident
    at_:ident i:num o:num link:num top:num : tactic =>
  `(tactic|
    (have h := ($h).forget (l' := [($link, 8, _)]) (by simpa using $at_)
     have run := h.run
     refine from_pc run.pc ?_
     have text := ($code).now h.locals.frame
     have ex := ($code).1
     dsimp only at text ex
     x86_block text
     simp only [zeroAdd, addZero, run.stack]
     have entry := fun (off : Nat) (fits : off + 16 ≤ 32) =>
       ($user).read (($own).read.field off 16 fits)
     refine ⟨by simpa [word] using entry 0 (by decide), putWords $user h.locals $code $i
       (of_decide_eq_true rfl) (by decide) fun m0 seat same text => ?_⟩
     have next := fun (off : Nat) (fits : off + 8 ≤ 32) =>
       same _ _ ((($own).frame h.locals.frame (off := $i) (l := 16)
         (by change $i + 16 ≤ $top; decide)).field off 8 fits)
     have n2 := next 16 (by decide)
     have n3 := next 24 (by decide)
     x86_block text
     try simp only [zeroAdd]
     rw [show readLE m0 (_ + 16) 8 = _ from n2, show readLE m0 (_ + (16 + 8)) 8 = _ from n3]
     refine ⟨entry 16 (by decide), putWords $user seat $code ($i + 16) (of_decide_eq_true rfl)
       (by decide) fun m1 seat _ text => ?_⟩
     x86_block text
     simp only [zeroAdd, addZero, run.stack]
     have c0 := seat.holds ($i, 8, _) (.tail _ (.tail _ (.head _)))
     have c1 := seat.holds ($i + 8, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
     rw [show readLE m1 ($sp + $i) 8 = _ from c0,
       show readLE m1 ($sp + ($i + 8)) 8 = _ from c1]
     refine ⟨view $user seat.frame (by change _ ≤ $top; decide), putWords $user seat $code $o
       (of_decide_eq_true rfl) (by decide) fun m2 seat _ text => ?_⟩
     have c2 := seat.holds ($i + 16, 8, _) (.tail _ (.tail _ (.head _)))
     have c3 := seat.holds ($i + 24, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
     x86_block text
     try simp only [zeroAdd]
     rw [show readLE m2 ($sp + ($i + 16)) 8 = _ from c2,
       show readLE m2 ($sp + ($i + (16 + 8))) 8 = _ from c3]
     refine ⟨view $user seat.frame (by change _ ≤ $top; decide), putWords $user seat $code ($o + 16)
       (of_decide_eq_true rfl) (by decide) fun m3 seat _ text => ?_⟩
     have back : readLE m3 ($sp + $link) 8 = _ := seat.holds ($link, 8, _) (by field_mem)
     have g0 := view $user (o := $link - 8) (n := 8) seat.frame (by change _ ≤ $top; decide)
     have g1 := view $user (o := $link) (n := 8) seat.frame (by change _ ≤ $top; decide)
     have done : ShaReply.argument m3 ($sp + word $o) 32 =
         ShaReply.argument ($s).mem (($s).regs 0) 32 := copied_halves (o := $o) seat.holds
     have seat := seat.forget (List.forall_mem_nil _)
     clear c0 c1 c2 c3 n2 n3 next
     x86_block text
     simp only [zeroAdd, run.stack]
     exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt $canonical,
       ⟨back, rfl, run.thread, run.low, run.high⟩, done, seat⟩))

end BtcLean.Impl.ISA.X86.Taproot
