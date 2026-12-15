import BtcLean.Impl.ISA.X86.ExecuteObjectEnd

/-!
  # The x86-64 CHECKSIG verifier copy

  Checked claims:
  * Four passes and the 32-byte tail copy the full 288 bytes.
  * The branch count and both advancing pointers come from the
    same linked execution.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {site src dst : Word} {i : Nat}

private def ObjectPoint (s : State) (src dst site : Word) (i : Nat) (t : State) : Prop :=
  t.pc = (if i < 4 then site else site + 51) ∧
  ObjectRegs s.regs t.regs ∧ t.fsBase = s.fsBase ∧
  t.regs 10 = src + word (64 * i) ∧ t.regs 2 = dst + word (64 * i) ∧
  t.regs 11 = word (4 - i) ∧ t.mem = copyFields s.mem src dst (8 * i)

private theorem part {off n : Nat} (apart : DisjointRead dst 288 src 288)
    (fit : off + n ≤ 288) : DisjointRead (dst + word off) n (src + word off) n :=
  ((apart.storeField off n fit).flip.storeField off n fit).flip

private theorem objectNext (point : ObjectPoint s src dst site i t) (below : i < 4)
    (mapped : Mapped site objectCode s.mem)
    (ex : UserSpan p.executable site objectCode.size)
    (read : UserSpan p.readable src 288) (write : UserSpan p.writable dst 288)
    (apart : DisjointRead dst 288 src 288) :
    ∃ v, CheckedTrace p t v ∧ ObjectPoint s src dst site (i + 1) v := by
  obtain ⟨pc, regs, tls, fromPtr, toPtr, counter, heap⟩ := point
  have frame : Framed s.mem t.mem dst 288 := by
    rw [heap]
    exact copyFields_span _ _ _ _ 36 (by omega) (by decide)
  rw [ite_eq_left below] at pc
  have fit : 64 * i + 64 ≤ 288 := by omega
  obtain ⟨_, v, trace, next, kept, base, from', to', count, group⟩ :=
    objectGroup (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (frame.mapped (missesText write ex) mapped) ex (read.field _ _ fit)
      (write.field _ _ fit) (part apart fit) fromPtr toPtr i below counter
  rw [show site + 0 = site from BitVec.add_zero site, ← pc] at trace
  refine ⟨v, trace, next, regs.trans kept, base.trans tls, ?_, ?_, count, ?_⟩
  · rw [from', Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [to', Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  rw [group, heap, show 64 * i = 8 * (8 * i) by omega, Nat.mul_succ]
  exact copyFields_append _ _ _ (by omega) apart

/-- Four checked iterations and the tail move every doubleword of
the verifier and retain the constructor's original interface. -/
theorem objectLoop (code : Mapped site objectCode s.mem)
    (exec : UserSpan p.executable site objectCode.size)
    (resume : (site + 69).toNat < 2 ^ 47)
    (read : UserSpan p.readable src 288) (write : UserSpan p.writable dst 288)
    (apart : DisjointRead dst 288 src 288) (pc : s.pc = site)
    (fromPtr : s.regs 10 = src) (toPtr : s.regs 2 = dst) (count : s.regs 11 = 4) :
    ∃ v, CheckedTrace p s v ∧ v.pc = site + 69 ∧ ObjectRegs s.regs v.regs ∧
      v.fsBase = s.fsBase ∧ v.mem = copyFields s.mem src dst 36 := by
  have init : ObjectPoint s src dst site 0 s := by
    refine ⟨pc, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, count, rfl⟩ <;>
      simp [fromPtr, toPtr, word]
  obtain ⟨t, path, addr, regs, tls, a, b, _, heap⟩ :=
    Core.Copy.run (rel := CheckedStep p) (n := 4) (ObjectPoint s src dst site) s init
      (fun _ small _ point => objectNext point small code exec read write apart)
  have frame : Framed s.mem t.mem dst 288 := by
    rw [heap]
    exact copyFields_span _ _ _ _ 36 (by decide) (by decide)
  have fit : 256 + 32 ≤ 288 := by decide
  obtain ⟨_, v, step, done, keep, fs, last⟩ :=
    objectEnd (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (frame.mapped (missesText write exec) code) exec resume
      (read.field _ _ fit) (write.field _ _ fit) (part apart fit) a b
  change t.pc = site + 51 at addr
  rw [← addr] at step
  refine ⟨v, path.trans step, done, regs.trans keep, fs.trans tls, ?_⟩
  rw [last, heap]
  exact copyFields_append _ 32 4 (by decide) apart

end BtcLean.Impl.ISA.X86.Execute
