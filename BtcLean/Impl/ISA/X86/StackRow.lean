import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # The stores of a push on x86-64

  The Go compiler stores a new item in the same way in every method: the depth,
  the length and the capacity of the item, and the address after a look at the
  flag of the write barrier. The tactic here follows these stores. It starts
  behind the comparison of the depth with the capacity of the table.
-/

namespace BtcLean.Impl.ISA.X86

/-- `go_row user code quiet text run b free here F x ptr size room [eqs]` follows the stores of
a push of the item `x`. The flag of the write barrier lies `F` bytes after the start `here` of
the code. The three arguments `ptr`, `size` and `room` show that the registers hold the item, and
the equations `eqs` give the other registers. Afterwards `b` describes the longer stack. -/
macro (name := goRow) "go_row " user:ident code:ident quiet:term:max text:ident run:ident
    b:ident free:ident here:ident F:num x:term:max ptr:term:max size:term:max
    room:term:max " [" eqs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    go_step $text:ident $run:ident [$eqs,*]
    refine StackStage.pushCount $b $user $code $x (by first | rfl | bv_decide) rfl
      fun _ w $text => ?_
    go_step $text:ident $run:ident [Nip.triple, Nip.octuple, Nip.below_slot, $eqs,*]
    refine StackStage.pushSize $b w $free $user $code rfl $size fun _ w $text => ?_
    go_step $text:ident $run:ident [Nip.triple, Nip.octuple, Nip.below_slot, $eqs,*]
    refine StackStage.pushRoom $b w $free $user $code rfl $room fun _ w $text => ?_
    have flag : $here + BitVec.ofNat 64 $F:num = TokenizerImages.btcdAMD64Barrier := by decide
    go_step $text:ident $run:ident []
    rw [flag, Quiet.now $quiet w.stage.kept.frame, ite_eq_left (by decide)]
    refine ⟨Canonical.read $user (by
      simpa using (($quiet).1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
    go_step $text:ident $run:ident [Nip.triple, Nip.octuple, Nip.below_slot, $eqs,*]
    refine StackStage.pushAddress $b w $free $user $code rfl $ptr fun _ $b _ $text => ?_
    clear w flag))

end BtcLean.Impl.ISA.X86
