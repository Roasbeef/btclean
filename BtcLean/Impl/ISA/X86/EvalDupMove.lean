import BtcLean.Impl.ISA.X86.EvalDupBulk

/-!
  # Exact bytes in the x86-64 OP_DUP temporary

  The loader assumptions apply only to nontrivial copies. The
  one-byte branch uses its checked load and store directly.

  Checked claims:
  * Both routes reach offset 6831 with the full original stack
    limits and every copied byte in a separate allocation.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

/-- A bulk copy requires a protected import and a framed memmove
response. The import cell avoids both the scratch area and the
temporary header. -/
def Library (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low old : Word) (n : Nat) (m : Memory) (count : Nat := 1) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    Span live (bias + coreAMD64MemmoveSlot) 8 ∧
    DisjointRead (low + 16) 120 (bias + coreAMD64MemmoveSlot) 8 ∧
    DisjointRead sp 1848 (bias + coreAMD64MemmoveSlot) 8 ∧
    Memmove.Runtime p (protectedAt live sp old count) fn response

/-- A one-byte source reaches the same publication point as the
resolved bulk move without invoking an external copy operation. -/
theorem move (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (run : Allocated p live response bias sp old ptr bytes.length s
      ⟨if bytes.length = 1 then site bias + 3007 else site bias + 143,
        r, .compare true (word bytes.length) 1, heap, fs⟩ count)
    (same : s.mem = m) (kept : Before live sp old m heap count)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (reg : r 1 = ptr) (src : r 6 = buf) (size : r 0 = word bytes.length)
    (alloc : DataAllocation (beforeMove live old count) p ptr bytes.length)
    (library : Library p live response bias fn sp low old bytes.length m count) :
    ∃ t, ViaCopy p live response bias fn sp old buf ptr bytes.length
        ⟨if bytes.length = 1 then site bias + 3007 else site bias + 143,
          r, .compare true (word bytes.length) 1, heap, fs⟩ t count ∧
      Ready (site bias) sp fs (r 12) ptr (lastSlot old count) bytes.length t ∧
      Copied (protectedAt live sp old count) sp ptr buf bytes.length heap t.mem := by
  have keptText := env.protect env.text (textAway env.caller.write env.exec)
  have image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript heap :=
    run.mapped (same ▸ env.image) env.exec keptText
  have fresh : DataAllocation (protectedAt live sp old count) p ptr bytes.length :=
    StackItems.restrictFresh alloc fun _ h => h.imp_left And.left
  by_cases one : bytes.length = 1
  · have test := region_mapped image 9663 21
    have testEx := region_span env.exec (show 9663 + 21 ≤ coreAMD64EvalScript.size
      by decide +kernel)
    have code := region_mapped image 10391 16
    have fetch := region_span env.exec (show 10391 + 16 ≤ coreAMD64EvalScript.size
      by decide +kernel)
    have cold : site bias + 3007 = bias + coreAMD64EvalScriptBase + 9663#64 := by
      rw [site, BitVec.add_assoc]
      rfl
    have body : site bias + 3735 = bias + coreAMD64EvalScriptBase + 10391#64 := by
      rw [site, BitVec.add_assoc]
      rfl
    rw [← cold_eq.1, ← cold] at test testEx
    rw [← cold_eq.2, ← body] at code fetch
    obtain ⟨arg, head⟩ := env.stackAt kept
    have read := env.payload.1
    have gap := fresh.apart (env.protect env.payload.2.1 env.payload.2.2.1)
    simp only [one, ite_true, ViaCopy] at gap read fresh ⊢
    obtain ⟨_, t, path, ready, copy⟩ :=
      inlineCopy (fs := fs) test code top bp reg src env.frame.1 arg env.caller.output.2.1
        head read fresh.2.1 gap (env.code.2.1.2 175 (by decide +kernel)).1 testEx fetch
    have steady : Heap.Preserved (protectedAt live sp old count) (sp - 8) 8 heap heap :=
      fun _ _ _ _ => rfl
    exact ⟨t, path, ready, steady.copy fresh copy, copy.2⟩
  obtain ⟨⟨stub, ex, readable, value, valid⟩, liveStub, slot, away, free, runtime⟩ :=
    library (by have := env.size.1; omega)
  have lowSlot := linkGap env.caller.depth away
  have loader : Memmove.Resolved p bias fn heap :=
    ⟨run.mapped (same ▸ stub) ex (env.protect liveStub (textAway env.caller.write ex)),
      ex, readable, (kept _ _ (env.protect slot away) lowSlot
        (free.storeField 736 24 (by decide))).trans value, valid⟩
  rw [ite_eq_right one]
  exact bulk env (run.mapped (same ▸ env.code.1) env.code.2.1 env.code.2.2) kept top bp
    reg src size fresh (by have := env.size.1; omega) loader lowSlot runtime

end BtcLean.Impl.ISA.X86.Eval.Dup
