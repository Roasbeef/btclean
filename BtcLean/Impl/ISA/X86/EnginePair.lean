import BtcLean.Impl.ISA.X86.EngineHash

/-!
  # Selecting the second x86-64 Go allocation

  With CLEANSTACK and SIGPUSHONLY off, the next split tests P2SH.
  When the test is disabled or the locking script misses the
  script-hash template, both paths rejoin at the allocation. This
  includes 23-byte scripts that fail any of the three comparisons.

  Checked claims:
  * Both P2SH settings reach the same typed request on a mismatch.
  * The constructor saves the engine pointer and pushes its return link.
  * The script pair descriptor names 48 bytes of storage.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Verify.P2SH (matchesBytes)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {sp vm fs g : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The only stores since initialization saved the engine pointer and
pushed the continuation for the allocation of two script headers. -/
def PairRequest (m : Memory) (sp vm g fs : Word) (s : State) : Prop :=
  s.pc = btcdAMD64NewObjectBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = btcdAMD64ScriptPairTypeBase ∧
  s.mem = storeLE 8 (storeLE 8 m (sp + 184#64) vm) (sp + 0#64) (btcdAMD64NewEngineBase + 824)

private theorem request (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine
      (storeLE 8 m (sp + 184#64) vm))
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296) (rsp : r 4 = sp + 8)
    (bp : r 5 = sp + 192) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p
      ⟨btcdAMD64NewEngineBase + 812, r, f, storeLE 8 m (sp + 184#64) vm, fs⟩
      (PairRequest m sp vm (r 14) fs) := by
  x86_block mapped
  simp only [rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  exact ⟨by change btcdAMD64NewObjectBase.toNat < 2 ^ 47; decide,
    _, .refl, rfl, BitVec.add_zero _, bp, rfl, rfl, lo, hi, rfl, rfl⟩

/-- When the P2SH bit is set and the script has length 23, its
bytes are readable and do not match the P2SH template. -/
def NoHash (p : Permissions) (m : Memory) (sp vm : Word) : Prop :=
  (((readLE m vm 4).truncate 32).zeroExtend 64).getLsbD 0 = true →
    readLE m (sp + 232#64) 8 = 23 →
      let data := readLE m (sp + 224#64) 8
      UserSpan p.readable data 23 ∧ matchesBytes m data = false

private theorem afterPrefix {s t : State} {post : State → Prop}
    (user : s.pc.toNat < 2 ^ 47) (path : CheckedTrace p s t)
    (h : CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨_, out, run, result⟩ := h
  exact ⟨user, out, path.trans run, result⟩

/-- With CLEANSTACK and SIGPUSHONLY off, the constructor requests
the script pair if the P2SH check is disabled or fails to match. -/
theorem requestPairUnlessHash (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296) (read : UserSpan p.readable sp 296)
    (flag : UserSpan p.readable vm 4)
    (rsp : r 4 = sp + 8) (bp : r 5 = sp + 192) (dst : r 1 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (clean : (r 2).getLsbD 5 = false) (push : (r 2).getLsbD 10 = false)
    (skip : NoHash p (storeLE 8 m (sp + 184#64) vm) sp vm) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 418, r, f, m, fs⟩
      (PairRequest m sp vm (r 14) fs) := by
  x86_block mapped
  rw [clean, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply continueWrite mapped safe
  · exact Framed.write (by decide) (fun _ _ _ => rfl)
  intro image kept
  x86_block image
  rw [push, ite_eq_left (by decide)]
  x86_block image
  simp only [zeroAdd, addZero, dst]
  refine ⟨flag, ?_⟩
  split
  · x86_block image 812
    simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd]
    iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
    apply request image ex write <;> assumption
  · x86_block image
    simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    rename_i enabled
    by_cases len : readLE (storeLE 8 m (sp + 184#64) vm) (sp + 232#64) 8 = 23
    · obtain ⟨access, miss⟩ := skip (by simpa using enabled) len
      rw [len, ite_eq_right (by decide)]
      generalize eq : put _ 7 _ = regs
      have stack : regs 4 = sp + 8 := by rw [← eq]; exact rsp
      obtain ⟨user, ⟨pc, rs, flags, out, tls⟩, path, addr, _, result, kept, segment, mem⟩ :=
        inspectHash (fs := fs) (f := Flags.compare true 23 23) image ex read stack rfl access
      dsimp only at addr result kept segment mem
      subst pc tls out
      rw [miss, ite_eq_right (by decide)] at result
      refine afterPrefix user path ?_
      x86_block image
      rw [result, ite_eq_left (by decide)]
      have same (i : Nat) (h₂ : i ≠ 2) (h₇ : i ≠ 7) (h₈ : i ≠ 8) (h₉ : i ≠ 9) :
          rs i = r i := by
        rw [kept i h₈ h₉, ← eq]
        simp only [put, h₂, h₇, ↓reduceIte]
      rw [← same 14 (by decide) (by decide) (by decide) (by decide)]
      apply request image ex write <;> rw [same _ (by decide) (by decide) (by decide) (by decide)]
        <;> assumption
    rw [ite_eq_left (by simpa using len)]
    x86_block image
    simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    apply request image ex write <;> assumption

/-- For either P2SH setting, with CLEANSTACK and SIGPUSHONLY off and
a locking script of length other than 23, execution reaches the linked
allocation request for the two script headers. -/
theorem requestPair (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296) (read : UserSpan p.readable sp 296)
    (flag : UserSpan p.readable vm 4)
    (rsp : r 4 = sp + 8) (bp : r 5 = sp + 192) (dst : r 1 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (clean : (r 2).getLsbD 5 = false) (push : (r 2).getLsbD 10 = false)
    (short : readLE m (sp + 232#64) 8 ≠ 23) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 418, r, f, m, fs⟩
      (PairRequest m sp vm (r 14) fs) := by
  refine requestPairUnlessHash mapped ex safe write read flag rsp bp dst lo hi clean push ?_
  intro _ size
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)] at size
  exact (short size).elim

variable {s : State} {orig : Memory} {script len cap : Word}

/-- The initialized engine address and the call link occupy separate
slots and all constructor spills remain intact. -/
theorem PairRequest.saved (req : PairRequest m sp vm g fs s)
    (saved : Spills orig m sp r script len cap) :
    readLE s.mem (sp + 184#64) 8 = vm ∧
    readLE s.mem sp 8 = btcdAMD64NewEngineBase + 824 ∧
    Spills orig s.mem sp r script len cap := by
  obtain ⟨_, _, _, _, _, _, _, _, heap⟩ := req
  rw [heap]
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · rw [BitVec.add_zero, Scan.read_eight]
  constructor <;> simp (disch := decide) only [DisjointRead.read_field]
  exacts [saved.length, saved.capacity, saved.ptr, saved.bp, saved.link, saved.itab,
    saved.fetcher, saved.pk, saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags,
    saved.sigCache, saved.hashCache, saved.amount]

/-- The two stack writes preserve all reads outside the constructor's frame. -/
theorem PairRequest.framed (req : PairRequest m sp vm g fs s) : Framed m s.mem sp 296 := by
  obtain ⟨_, _, _, _, _, _, _, _, heap⟩ := req
  rw [heap]
  exact Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- The type pointer at the second newobject entry identifies 48 bytes
of storage for two Go slice headers. -/
theorem PairRequest.size (req : PairRequest m sp vm g fs s)
    (desc : Mapped btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType s.mem) :
    readLE s.mem (s.regs 0) 8 = 48 := by
  obtain ⟨_, _, _, _, _, _, _, ty, _⟩ := req
  have obs := BtcLean.Impl.Btcd.RiscV.Text.readText (by decide +kernel) desc 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at obs
  rw [ty, obs]
  decide +kernel

end BtcLean.Impl.ISA.X86.NewEngine
