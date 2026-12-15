import BtcLean.Impl.ISA.X86.EngineWitnessOpEndResult

/-!
  # The linked x86-64 deletion reader call

  Checked claims:
  * The real +506 block reloads the program base and capacity,
    pushes +527 and transfers to the checked reader.
  * The reader restores the deletion frame and returns its cursor
    through that same link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

/-- The two helper writes and one link write stay inside the same
24-byte scratch interval, including when the final cursor is exhausted. -/
structure OpEndResult (idx : Nat) (s u t : State) : Prop where
  /-- The checked caller leads to the opcode reader. -/
  trace : CheckedTrace permissions s u
  /-- The target is the measured helper. -/
  entry : u.pc = btcdAMD64ScriptOpEndBase
  /-- The original cursor and three program words are forwarded. -/
  args : u.regs 0 = 0x9000 ∧ u.regs 3 = 25 ∧ u.regs 1 = 25 ∧ u.regs 7 = word idx
  /-- The pushed link is used for the return. -/
  ret : Returns permissions u (· = t)
  /-- The actual return site tests the sign of AX. -/
  pc : t.pc = btcdAMD64FindAndDeleteBase + 527
  /-- The enclosing procedure recovers its BP and aligned stack. -/
  caller : t.regs 4 = findSP + 8 ∧ t.regs 5 = findSP + 120 ∧ t.regs 14 = 0x6000 ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- AX gives the next start or minus one. -/
  value : t.regs 0 = opEndValue idx
  /-- Only the two helper stores and pushed link can change. -/
  frame : Framed s.mem t.mem (findSP - 8) 24

/-- The checked call reloads the program and returns to the same
deletion routine with a signed sentinel or the new cursor. -/
theorem FindView.invoke (view : FindView h bytes s.mem) (cursor : idx ∈ [0, 1, 2, 23, 24, 25])
    (pc : s.pc = btcdAMD64FindAndDeleteBase + 506)
    (caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0)
    (args : s.regs 3 = 25 ∧ s.regs 7 = word idx) :
    ∃ u t, OpEndResult idx s u t := by
  have image := view.code.code 3 rfl
  have call : CheckedArrives permissions
      ⟨btcdAMD64FindAndDeleteBase + 506, s.regs, s.flags, s.mem, s.fsBase⟩ (fun u =>
      u.pc = btcdAMD64ScriptOpEndBase ∧
      u.mem = storeLE 8 s.mem findSP (btcdAMD64FindAndDeleteBase + 527) ∧
      u.regs 4 = findSP ∧ u.regs 5 = findSP + 120 ∧ u.regs 14 = 0x6000 ∧
      u.regs 46 = 0 ∧ u.regs 47 = 0 ∧
      u.regs 0 = 0x9000 ∧ u.regs 3 = 25 ∧ u.regs 1 = 25 ∧ u.regs 7 = word idx) := by
    have mapped := image.1
    have ex := image.2.1
    have add (x : Word) : 0 + x = x := BitVec.zero_add x
    x86_block mapped
    simp only [caller.1, add, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_sub_cancel]
    exact ⟨readable (by decide), readable (by decide), writable (by decide) (by decide),
      by dsimp only; decide, _, .refl, rfl, rfl, rfl, caller.2.1, caller.2.2.1,
      caller.2.2.2.1, caller.2.2.2.2, view.slots.2.2.2.2.1, args.1,
      view.slots.2.2.2.2.2.2.1, args.2⟩
  rw [← pc] at call
  obtain ⟨_, u, step, site, mem, top, bp, thread, lo, hi, base, len, cap, pos⟩ := call
  have link : readLE u.mem findSP 8 = btcdAMD64FindAndDeleteBase + 527 := by
    rw [mem, readLE_store64]
  have first : Framed s.mem u.mem (findSP - 8) 24 := by
    intro a n gap
    rw [mem]
    exact (gap.storeField 8 8 (by decide)).read_store _ _
  have frame : FindFrame s.mem u.mem := FindFrame.locals fun a n gap =>
    first a n (by simpa using gap.storeField 0 24 (by decide))
  have code := (view.after frame).code.code 2 rfl
  have bound : idx ≤ 25 := by simp at cursor; omega
  obtain ⟨_, v, start, site', flags, saved, sp, go, zero, high, _, ptr, size, offset⟩ :=
    opEndStart (f := u.flags) (fs := u.fsBase) (sp := findSP - 8)
      code.1 code.2.1 (writable (by decide) (by decide))
      (by rw [top]; decide) len pos bound
  rw [← site] at start
  have second : Framed u.mem v.mem (findSP - 8) 24 := by rw [saved]; exact opEndOutput
  have after : FindFrame s.mem v.mem := frame.trans (by rw [saved]; exact opEndFrame)
  obtain ⟨pre, t, path, decoded, jump, back, endSP, original, g', _, low', high', same, value⟩ :=
    (view.after after).nextOpcode cursor site' flags sp
      (by rw [saved, (opEndLinks _ _).1, link]) (ptr.trans base) size offset
  rw [sp, saved, (opEndLinks _ _).1] at back
  rw [sp, saved, (opEndLinks _ _).2] at original
  refine ⟨u, t, step, site, ⟨base, len, cap, pos⟩,
    ⟨pre, t, start.trans path, decoded, jump, rfl⟩, back.trans link,
    ⟨by rw [endSP, sp]; decide, original.trans bp, g'.trans (go.trans thread),
      low'.trans (zero.trans lo), high'.trans (high.trans hi)⟩, value, ?_⟩
  rw [same]
  exact fun _ _ gap => (second _ _ gap).trans (first _ _ gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
