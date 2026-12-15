import BtcLean.Impl.ISA.X86.EngineWitnessPatternFind
import BtcLean.Impl.ISA.X86.ExecuteFindReserve

/-!
  # The second x86-64 allocation request

  Checked claims:
  * The actual script size fixes capacity at 25. Both pointers,
    lengths, the script capacity and the two return links are saved.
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

/-- The linked allocator receives the base of the deletion frame. -/
def findSP : Word := patternSP - 128

/-- The allocator sees a zero-length byte slice with room for
the complete original locking script. -/
structure FindRequest (z3 a : State) : Prop where
  /-- The checked entry and five saves lead to the actual CALL. -/
  trace : CheckedTrace permissions z3 a
  /-- The next instruction is the allocator entry. -/
  pc : a.pc = btcdAMD64MakeSliceBase
  /-- The active frame, thread and zero vector still belong to the caller. -/
  caller : a.regs 4 = findSP ∧ a.regs 5 = findSP + 120 ∧ a.regs 14 = 0x6000 ∧
    a.fsBase = z3.fsBase ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- The selected byte type and both counts are the reached arguments. -/
  args : a.regs 0 = btcdAMD64ByteTypeBase ∧ a.regs 3 = 0 ∧ a.regs 1 = 25
  /-- Memory contains the exact eight saves and pushed return link. -/
  mem : a.mem = findSaved z3.mem findSP z3.regs

/-- The nonempty canonical pattern and real 25-byte locking
program take the guarded prologue and linked allocation call. -/
theorem PatternFind.reserve (find : PatternFind j h bytes z2 z3)
    (limit : bytes.length ≤ 520) : ∃ a, FindRequest z3 a := by
  have positive : z3.regs 6 ≠ 0 := by
    rw [find.pattern.2.1]
    have small := signatureTotal limit
    apply ne_of_apply_ne BitVec.toNat
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), signaturePush_length limit]
    change _ ≠ 0
    split_ifs <;> omega
  have code := find.code.code 3 rfl
  have ex := code.2.1
  obtain ⟨_, u, path, pc, saved, top, bp, g, tls, lo, hi, ax, cx, bx, si, di⟩ :=
    findStart (r := z3.regs) (f := z3.flags) (fs := z3.fsBase) (sp := findSP) code.1 ex
      (writable (by decide) (by decide)) (by rw [find.caller.2.2.1]; exact readable (by decide))
      (by rw [find.caller.2.2.1, find.guard]; decide) (find.caller.1.trans (by decide)) positive
  rw [← find.pc] at path
  obtain ⟨_, v, more, next, spills, same, fs⟩ :=
    findSpill (f := u.flags) (fs := u.fsBase) (Eval.preserve path code.1 ex) ex
      (writable (by decide) (by decide)) top
  rw [← pc] at more
  obtain ⟨_, a, tail, done, rsp, frame, thread, seg, zero, upper, ptr, len, cap, mem⟩ :=
    findReserve (sp := findSP) (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve (path.trans more) code.1 ex) ex (writable (by decide) (by decide))
      (by rw [same, top])
  rw [← next] at tail
  rw [same] at frame thread zero upper cap
  obtain ⟨_, _, sg, _, zl, zh⟩ := find.caller
  refine ⟨a, (path.trans more).trans tail, done,
    ⟨rsp, frame.trans bp, thread.trans (g.trans sg), seg.trans (fs.trans tls),
      zero.trans (lo.trans zl), upper.trans (hi.trans zh)⟩,
    ⟨ptr, len, cap.trans (bx.trans find.program.2.1)⟩, ?_⟩
  rw [mem, spills, saved, findSaved, findSpills, findSpills, ax, bx, cx, si, di]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
