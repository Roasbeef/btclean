import BtcLean.Impl.ISA.X86.ExecuteDropFields

/-!
  # Clearing the alternate stack after OP_0 on x86-64

  Step sees one main item and a cursor at the end of the one-byte
  script. It increments the opcode index and calls DropN on the
  alternate stack with a count of zero.

  Checked claims:
  * The OP_0 result passes the depth, cursor and conditional checks.
  * The public Execute call reaches DropN with the alternate stack
    pointer and a zero count.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State}

/-- The single-byte case reaches DropN after executing the initial
zero. The count is zero because the alternate stack is empty. -/
theorem AfterZero.drop (req : AfterZero live m s.mem old fs vm main (r 5) ra (r 14) t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = 1) :
    CheckedArrives p t (DropCall (afterZero s.mem (child old) vm main (r 5) ra)
      (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _, mem, header, _, kept⟩ := req
  dsimp only at addr top base thread seg lo hi nil mem header kept
  subst pc out tls
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE (afterZero s.mem (child old) vm main (r 5) ra) (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨idx, alt, depth⟩ := afterZero_counts h clear ra
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, ready, stack, bp, g, segment, l, u,
    receiver, same⟩ :=
    stackLimit (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      data.engine.1.2.1 top nil (afterZero_receiver clear item s.mem (r 5) ra) one alt
  dsimp only at ready stack bp g segment l u receiver same
  subst pc heap tls
  obtain ⟨cursor, len, err⟩ := tokenMemory_token h clear ra 0
  obtain ⟨_, v, path, done⟩ :=
    singleDone (f := fl) (fs := fs) method.1 method.2.1 (data.engine.apart method.2.2.1)
      data.engine.1.2.1 data.engine.2.1 (region layout.write env.write) stack (bp.trans base)
      (l.trans lo) (u.trans hi) receiver idx
      ((afterZero_engine h clear (by decide) (by decide) ra).trans err)
      ((afterZero_engine h clear (by decide) (by decide) ra).trans cursor)
      ((afterZero_engine h clear (by decide) (by decide) ra).trans (len.trans size))
      depth alt
  rw [g, thread] at done
  exact ⟨initial, v, run.trans path, done⟩

/-- For the one-byte OP_0 locking script and empty unlocking script,
Execute reaches the call to clear the empty alternate stack. -/
theorem dropAfterZero (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = 1) (ra : Word) :
    CheckedArrives p (invoke s ra) (DropCall (afterZero s.mem (child old) vm main (r 5) ra)
      (child old) fs vm (r 14)) := by
  obtain ⟨initial, t, run, req⟩ := firstZero ret env images ctx code stack free apart item
    size (by decide) (by decide) (by rfl) ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, step, result⟩ := req.drop success env images ctx clear item size
  exact ⟨initial, u, run.trans step, result⟩

end BtcLean.Impl.ISA.X86.Execute
