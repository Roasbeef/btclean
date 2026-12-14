import BtcLean.Impl.ISA.X86.VerifyOverBranch

/-!
  # The x86-64 verifier frame across a count error

  Outside the optional status pointer the failure path preserves
  exactly the same caller reads as success. The execution record
  and status slot are separate from all saved registers.

  Checked claims:
  * The verifier retains its saved fields, link and canary.
  * All protected caller reads survive the count failure.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VectorFrame (zeroAdd)
open Eval (CountFailure countError)
open Eval.Numeric (Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary ret err data stop fresh buf cap : Word} {s t u : State}
  {live remaining : Word → Prop} {holds : Memory → Prop} {response : State → Option State}
  {op : UInt8} {n : Nat}

/-- The count failure leaves the fixed verifier slots and the
caller's protected ranges intact. -/
theorem countFields
    (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : CountFailure holds live s.regs s.mem low sp fs (r 9) (base + 523) fresh t)
    (status : Status p sp (r 9)) (depth : sp = low + 136) (frame : Span live sp 2640) :
    Fixed s.mem t.mem sp ∧
    ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE s.mem a k := by
  obtain ⟨out, eq, prior⟩ := done.writes
  -- Compare the two possible status writes only at disjoint locations.
  have same (a : Word) (k : Nat) (away : r 9 ≠ 0 → DisjointRead (r 9) 4 a k) :
      readLE t.mem a k = readLE (Eval.reportSuccess out (r 9)) a k := by
    rw [eq, Eval.countError_read away]
    unfold Eval.reportSuccess
    split
    · rfl
    rename_i nz
    exact ((away nz).read_store _ _).symm
  have normalized : Effects live s.regs low sp (r 9) s.mem (Eval.reportSuccess out (r 9)) := by
    intro a k region below parent header
    apply Eval.Numeric.sameClear
    intro i hi
    have fits : i + 1 ≤ k := by omega
    have read := prior _ _
      ⟨region.field i 1 fits, below.field i 1 fits, header.field i 1 fits⟩ (parent.field i 1 fits)
    rw [readByte, readByte] at read
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) read
  constructor
  · intro off j lo hi obj outside
    rw [same _ _ (fun nz => by simpa using (status nz).2.field off.toNat j hi)]
    exact lockingFixed call normalized status depth frame off j lo hi obj outside
  intro a j safe
  exact (same a j safe.2.2.2).trans (lockingRead call normalized safe)

/-- The returned failure, checked prefix and preserved images supply
the verifier locations needed for the final sized deletes. -/
theorem Cleanup.afterCount (old : Cleanup p remaining base sp fs canary ret r s.mem)
    (subset : ∀ a, remaining a → live a) (frame : Span live sp 2640)
    (key : DisjointRead low 136 (fs + 40) 8) (depth : sp = low + 136)
    (same : Fixed s.mem t.mem sp)
    (keep : ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE s.mem a k)
    (images : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code s.mem →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem) :
    Cleanup p remaining base sp fs canary ret r t.mem := by
  have link : Protected live low sp (r 9) (sp + 2632#64) 8 := by
    refine ⟨frame.field 2632 8 (by decide), ?_, old.link.2.1⟩
    intro i hi
    rw [depth, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 136 ≤ (136 + (2632 + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have tls : Protected live low sp (r 9) (fs + 40) 8 :=
    ⟨old.key.2.2.1.mono subset, key, old.key.2.1⟩
  exact ⟨⟨images old.code.1 old.code.2.1 (old.code.2.2.mono subset), old.code.2⟩,
    ⟨images old.release.1 old.release.2.1 (old.release.2.2.mono subset), old.release.2⟩,
    old.access, old.write, old.frame, old.aligned, old.stack,
    ⟨old.link.1, old.link.2.1, (keep _ _ link).trans old.link.2.2.1, old.link.2.2.2⟩,
    same.saved old.saved, old.key.1, old.key.2.1, old.key.2.2.1,
    (keep _ _ tls).trans old.key.2.2.2⟩

end BtcLean.Impl.ISA.X86.Verify
