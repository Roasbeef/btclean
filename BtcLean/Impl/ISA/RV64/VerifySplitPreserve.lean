import BtcLean.Impl.ISA.RV64.VerifySplitEntry
import BtcLean.Impl.ISA.RV64.VerifyInheritedInputs
import BtcLean.Impl.ISA.RV64.VerifySequenceSpend
import BtcLean.Impl.ISA.RV64.EvalSplitReturn

/-!
  # Reusing RV64 copy resources after a script switch

  The unlock and lock interpreters reuse the same private stack.
  Only the constants, guard and linked text need to survive.

  Checked claims:
  * The first evaluation preserves all copy and release inputs.
  * The disabled witness check does not read any witness data.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

private theorem keepTextAt {a : Word} {code : Array (BitVec 8)}
    (h : LoadedText p remaining m sp (r 15) a code)
    (sub : ∀ x, remaining x → live x)
    (write : Span p.writable low 144)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE heap x k = readLE m x k) :
    LoadedText p remaining heap sp (r 15) a code :=
  ⟨(Protected.ofText write h.2.1 (h.2.2.2.mono sub) h.2.2.1).mapped keep h.1, h.2⟩

/-- The zero-flag verifier suffix can still run after the unlocking
push. Its witness projection is unused. -/
theorem Suffix.disabled {witness : List (List UInt8)}
    (h : Suffix p live remaining m bias sp low guard r .none witness)
    (write : Span p.writable low 144)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE heap x k = readLE m x k) :
    Suffix p live remaining heap bias sp low guard r .none witness :=
  { h with
    p2sh := keepTextAt h.p2sh (fun _ h => h) write keep
    program := keepTextAt h.program (fun _ h => h) write keep
    release := keepTextAt h.release h.subset write keep
    vector := fun enabled => by cases enabled }

/-- The original stack helper, size constants, canary and delete
entry still supply the second interpreter after the first allocation. -/
theorem Zero.protectedReads
    (h : Zero p live remaining m bias sp guard canary r)
    (env : Environment p heap (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (write : Span p.writable low 144)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (inverseGap : DisjointRead low 144 (bias + coreRV64InverseThreeBase) coreRV64InverseThree.size)
    (maxGap : DisjointRead low 144 (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE heap x k = readLE m x k) :
    Zero p live remaining heap bias sp guard canary r := by
  have a := h.copy
  obtain ⟨location, cell, _⟩ := Eval.copyTarget bias
  obtain ⟨inv, max, alloc⟩ := StackCopy.addresses bias
  change bias + coreRV64StackCopyBase + 0x2f6bca#64 = bias + coreRV64InverseThreeBase at inv
  change bias + coreRV64StackCopyBase + 0x2f9a5a#64 = bias + coreRV64VectorMaxBase at max
  rw [location] at cell
  have ax := h.alloc
  rw [← alloc] at ax
  refine { h with release := keepTextAt h.release h.subset write keep
                  copy := { a with
                    code := ⟨a.code.span, a.code.apart, ?_⟩
                    alloc := ⟨a.alloc.span, a.alloc.apart, ?_⟩
                    cell := ⟨a.cell.1, ?_, a.cell.2.2⟩
                    inv := ⟨?_, a.inv.2⟩
                    maximum := ⟨?_, a.maximum.2⟩
                    key := ⟨a.key.1, a.key.2.1, env.value.2.1, a.key.2.2.2⟩ } }
  · exact (Protected.ofText write a.exec a.code.span h.helper).mapped keep a.code.mapped
  · exact (Protected.ofText write a.entry a.alloc.span ax).mapped keep a.alloc.mapped
  · rw [cell]
    exact env.ptr.2.1
  · refine Protected.mapped (live := live) ?_ keep a.inv.1
    rw [inv]
    exact ⟨h.factor, inverseGap, h.inv⟩
  · refine Protected.mapped (live := live) ?_ keep a.maximum.1
    rw [max]
    exact ⟨maximum, maxGap, h.maximum⟩

end BtcLean.Impl.ISA.RV64.Verify
