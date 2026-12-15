import BtcLean.Impl.ISA.X86.EngineWitnessOpEndRead

/-!
  # The returned x86-64 deletion cursor

  Checked claims:
  * The last cursor returns minus one without reading the script.
    At all five other starts AX returns the next token boundary.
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

/-- A direct push consumes its length byte and twenty more bytes.
At script end the signed sentinel is minus one. -/
def opEndValue (idx : Nat) : Word :=
  if idx = 25 then -1 else word (if idx = 2 then 23 else idx + 1)

/-- All six possible cursors use the actual branch and RET from
the two saved words and the incoming cursor test. -/
theorem FindView.nextOpcode (view : FindView h bytes u.mem)
    (cursor : idx ∈ [0, 1, 2, 23, 24, 25])
    (site : u.pc = btcdAMD64ScriptOpEndBase + (if idx = 25 then 283 else 18))
    (tested : u.flags = Flags.compare true 25 (word idx))
    (top : u.regs 4 = findSP - 8)
    (link : readLE u.mem (findSP - 8 + 8) 8 = btcdAMD64FindAndDeleteBase + 527)
    (base : u.regs 0 = 0x9000) (len : u.regs 3 = 25) (atIdx : u.regs 7 = word idx) :
    Returns permissions u (OpEndBack u.mem u.regs u.fsBase (opEndValue idx)) := by
  have code := view.code.code 2 rfl
  have read : UserSpan permissions.readable (u.regs 4) 16 := by
    rw [top]
    exact readable (by decide)
  have ret : (readLE u.mem (u.regs 4 + 8) 8).toNat < 2 ^ 47 := by
    rw [top, link]
    decide
  by_cases last : idx = 25
  · rw [ite_eq_left last] at site
    have run := opEndStop (f := u.flags) (fs := u.fsBase) code.1 code.2.1 read ret
    rw [← site] at run
    rw [opEndValue, ite_eq_left last]
    exact run
  rw [ite_eq_right last] at site
  have small : idx < 25 := by simp at cursor; omega
  have script : UserSpan permissions.readable 0x9000 25 := readable (by decide)
  obtain ⟨_, v, steps, pc, mem, sp, thread, lo, hi, fs, width, dx, count⟩ :=
    opEndRead (fs := u.fsBase) code.1 code.2.1 (script.field idx 1 small)
      base len atIdx tested small (view.instruction cursor small)
  rw [← site] at steps
  have run : Returns permissions v (OpEndBack v.mem v.regs v.fsBase (opEndValue idx)) := by
    have mapped := mem.symm ▸ code.1
    have readable : UserSpan permissions.readable (v.regs 4) 16 := sp.symm ▸ read
    have link : (readLE v.mem (v.regs 4 + 8) 8).toNat < 2 ^ 47 := by rw [sp, mem]; exact ret
    by_cases push : idx = 2
    · rw [ite_eq_left push] at pc
      have path := opEndPush (f := v.flags) (fs := v.fsBase) mapped code.2.1 readable link
        width (count push) (by rw [dx, push]; rfl)
      rw [← pc] at path
      rw [opEndValue, ite_eq_right last, ite_eq_left push]
      exact path
    rw [ite_eq_right push] at pc
    have path := opEndSingle (f := v.flags) (fs := v.fsBase) mapped code.2.1 readable link
    rw [← pc, dx] at path
    rw [opEndValue, ite_eq_right last, ite_eq_right push, word, BitVec.ofNat_add]
    exact path
  obtain ⟨before, t, path, decoded, jump, back⟩ := run
  refine ⟨before, t, steps.trans path, decoded, jump, ?_⟩
  rw [OpEndBack, mem, sp, thread, fs, lo, hi] at back
  exact back

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
