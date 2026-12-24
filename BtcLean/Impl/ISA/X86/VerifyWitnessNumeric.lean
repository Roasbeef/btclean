import BtcLean.Impl.ISA.X86.VerifyWitnessSetup

/-!
  # Core x86-64 numeric helpers at the OP_1 entry

  Serialization and insertion use the same stack link. Their nested
  allocator links differ by 32 bytes. The replay stack has room for
  both frames and the two caller-owned vector headers.

  Checked claims:
  * The two linked helpers, dispatch table and allocator are mapped.
  * The pushed links and vector outputs are disjoint from the TLS
    canary. The number and move calls meet their frame contracts.
-/

namespace BtcLean.Impl.ISA.X86.VerifyWitness

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead readLE readLE_store64)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (Outside arguments pushLink pushLink_read serializerLive)

set_option maxRecDepth 65536

variable {a pc base : Word} {n size : Nat}

private theorem image {i : Nat} {code : Array (BitVec 8)} {keep : Word → Prop}
    (idx : parts[i]? = some (.image a code)) (extent : a.toNat + code.size ≤ 2 ^ 64)
    (start : 0x29000 ≤ a.toNat) (top : base.toNat + size ≤ 0x29000)
    (extend : ∀ x, live x → keep x) :
    Core.Heap.Image keep base size (pushLink memory low pc) a code := by
  have earlier : DisjointRead low 136 a code.size :=
    separate (by decide) extent (.inl (le_trans (by decide) start))
  have frame : Scan.Framed memory (pushLink memory low pc) low 136 :=
    fun _ _ safe => pushLink_read safe _
  exact ⟨(held extent (.inr (.inr (le_trans (by decide) start)))).mono extend,
    separate (by omega) extent (.inl (top.trans start)),
    frame.mapped earlier (Segment.mapped ordered idx)⟩

private theorem tls :
    readLE (pushLink memory low pc) (0x6000 + 40) 8 = 0xc0ffee :=
  (pushLink_read (separate (by decide) (by decide) (by decide)) _).trans canary

private theorem canonical (bound : pc.toNat < 2 ^ 47) :
    (readLE (pushLink memory low pc) (low + 128#64) 8).toNat < 2 ^ 47 := by
  rw [pushLink, readLE_store64]
  exact bound

private theorem extra (fit : a.toNat + n ≤ 2 ^ 64)
    (away : (0x6000 ≤ a.toNat ∧ a.toNat + n ≤ 0x27528) ∨ 0x27558 ≤ a.toNat) :
    Span (serializerLive live low) a n :=
  (held fit (.inr away)).mono (fun _ v => .inl v)

private theorem numberFrame : Span (serializerLive live low) low 136 := by
  apply interval (by decide)
  intro x lower _
  have bottom : low.toNat = 0x27538 := rfl
  by_cases inside : x.toNat < 0x27558
  · right
    rw [BitVec.toNat_sub]
    omega
  · exact .inl (.inr (.inr (by omega)))

private theorem number : Number.Inputs permissions (serializerLive live low)
    (pushLink memory low (coreAMD64EvalScriptBase + 1094 + 1159))
    (arguments regs low (sp + 352) 1) coreAMD64ScriptNumBase low 0x6000 0xc0ffee where
  code := image (i := 9) rfl (by decide +kernel) (by decide) (by decide) (fun _ h => .inl h)
  alloc := image (i := 16) rfl (by decide +kernel) (by decide) (by decide) (fun _ h => .inl h)
  exec := executable (by decide) (by decide +kernel)
  entry := executable (by decide) (by decide +kernel)
  stack := rfl
  aligned := by decide
  frame := numberFrame
  read := readable (by decide)
  write := writable (by decide) (by decide)
  link := canonical (by decide)
  key := ⟨extra (by decide) (by decide), readable (by decide), tls,
    separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  output := ⟨extra (by decide) (by decide), writable (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

private theorem move : StackMove.Inputs permissions live
    (pushLink memory low (coreAMD64EvalScriptBase + 1094 + 1174))
    (arguments regs low (sp + 1984) (sp + 352)) coreAMD64StackMoveBase
    (low + 32) 0x6000 0xc0ffee where
  code := image (i := 8) rfl (by decide +kernel) (by decide) (by decide) (fun _ h => h)
  alloc := image (i := 16) rfl (by decide +kernel) (by decide) (by decide) (fun _ h => h)
  exec := executable (by decide) (by decide +kernel)
  entry := executable (by decide) (by decide +kernel)
  stack := rfl
  aligned := by decide
  frame := held (by decide) (by decide)
  read := readable (by decide)
  write := writable (by decide) (by decide)
  link := canonical (by decide)
  key := ⟨held (by decide) (by decide), readable (by decide), tls,
    separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩
  output := ⟨held (by decide) (by decide), readable (by decide), writable (by decide) (by decide),
    separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  source := ⟨held (by decide) (by decide), readable (by decide), writable (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

private theorem stable (fit : a.toNat + n ≤ 2 ^ 64)
    (start : (0x6000 ≤ a.toNat ∧ a.toNat + n ≤ 0x27528) ∨ 0x27558 ≤ a.toNat)
    (stack : a.toNat + n ≤ low.toNat ∨ sp.toNat ≤ a.toNat)
    (slot : a.toNat + n ≤ (sp + 352#64).toNat ∨ (sp + 352#64).toNat + 24 ≤ a.toNat) :
    Outside live low (sp + 352#64) a n :=
  ⟨held fit (.inr start), separate (by decide) fit stack.symm,
    separate (by decide) fit slot.symm⟩

/-- The linked number serializer and stack move can construct the
first item for OP_1 without altering any required live fields. -/
theorem push : Verify.PushInputs permissions live memory coreAMD64EvalScriptBase sp low
    0x6000 0xc0ffee regs 1 where
  image := held (by decide +kernel) (by decide +kernel)
  table := Segment.mapped (i := 17) ordered rfl
  read := readable (by decide)
  tableSafe := ⟨⟨separate (by decide) (by decide +kernel) (by decide +kernel),
    fun _ => separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  depth := rfl
  write := writable (by decide) (by decide)
  number := number
  safe := by
    constructor <;> exact stable (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  move := move

end BtcLean.Impl.ISA.X86.VerifyWitness
