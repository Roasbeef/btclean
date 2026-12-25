import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # Tactics for btcd's stack methods on x86-64

  The Go compiler puts the code of a push into every method that pushes. The
  tactics here follow that code and the ends of the methods.
-/

namespace BtcLean.Impl.ISA.X86

/-- `go_append user code quiet text run b free here F x ptr size room` follows
the code of a push of the item `x`, from the comparison of the capacity to the
last store. The flag of the write barrier lies `F` bytes after the start `here`
of the code. The last three arguments show that the registers hold the item.
Afterwards `b` describes the longer stack. -/
macro (name := goAppend) "go_append " user:ident code:ident quiet:term:max text:ident run:ident
    b:ident free:ident here:ident F:num x:term:max ptr:term:max size:term:max
    room:term:max : tactic =>
  `(tactic| (
    rw [ite_eq_left (fits_array $free (StackStage.owned $b).small)]
    go_step $text:ident $run:ident []
    refine StackStage.pushCount $b $user $code $x (by first | rfl | bv_decide) rfl
      fun _ w $text => ?_
    go_step $text:ident $run:ident [Nip.triple, Nip.octuple, Nip.below_slot]
    refine StackStage.pushSize $b w $free $user $code rfl $size fun _ w $text => ?_
    go_step $text:ident $run:ident [Nip.triple, Nip.octuple, Nip.below_slot]
    refine StackStage.pushRoom $b w $free $user $code rfl $room fun _ w $text => ?_
    have flag : $here + BitVec.ofNat 64 $F:num = TokenizerImages.btcdAMD64Barrier := by decide
    go_step $text:ident $run:ident []
    rw [flag, Quiet.now $quiet w.stage.kept.frame, ite_eq_left (by decide)]
    refine ⟨Canonical.read $user (by
      simpa using (($quiet).1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
    go_step $text:ident $run:ident [Nip.triple, Nip.octuple, Nip.below_slot]
    refine StackStage.pushAddress $b w $free $user $code rfl $ptr fun _ $b _ $text => ?_
    clear w flag))

end BtcLean.Impl.ISA.X86
