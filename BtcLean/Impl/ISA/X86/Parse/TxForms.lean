import BtcLean.Impl.ISA.RV64.Parse.TxForms
import BtcLean.Impl.ISA.X86.Parse.TxWitness

/-!
  # All forms of a transaction in Core's transaction reader on x86-64

  Checked claims:
  * `txParts`: the function brings everything but the lock time to memory, or it
    throws where the decoder refuses.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice)
open BtcLean.Impl.ISA.RV64.Parse (Room OpenVector Made scriptRoom cost rest_none rest_zero
  rest_legacy made_bares fits_legacy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b q : Word}
  {size : Nat} {ver : UInt32} {tail : List UInt8} {m : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The code behind the first allocation. It has read the version `ver`, and the
bytes `tail` are left. -/
theorem txParts (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (s : TxMid p lib H fs kind v l r m a b size q ver 0 tail m) (u3 : u 3 = 1#64)
    (u4 : u 4 = r 4 - 312#64) (df : Forward u)
    (ins : readLE m (r 4 - 120#64) 8 = 0#64 ∧ readLE m (r 4 - 112#64) 8 = 0#64 ∧
      readLE m (r 4 - 104#64) 8 = 0#64)
    (outs : readLE m (r 4 - 96#64) 8 = 0#64 ∧ readLE m (r 4 - 88#64) 8 = 0#64 ∧
      readLE m (r 4 - 80#64) 8 = 0#64)
    (room : Room H m (3 * tail.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadTxBase + 393#64, u, g, m, fs⟩
      (TxDrafted p lib H fs kind v l r m a b size q ver (3 * tail.length) tail) := by
  have mid := s
  obtain ⟨i1, i2, i3⟩ := ins
  obtain ⟨z1, z2, z3⟩ := outs
  have env := mid.env
  have argument := mid.argument
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have stack := site.stack
  have low := mid.since.owned owns.stack
  have code' := code .readTx
  x_run code'
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 256#64, 8), (r 4 - 248#64, 8), (r 4 - 320#64, 8)] m out ∧
    readLE out (r 4 - 256#64) 8 = r 4 - 96#64 ∧ readLE out (r 4 - 248#64) 8 = r 4 - 120#64 ∧
    readLE out (r 4 - 320#64) 8 = 2143325#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, outPlace1, inPlace1, back, env1⟩ => ?_
  have mid1 := mid.called site owns stores outPlace1 inPlace1 env1
  have headers := (Since.changes (H := H) stores (by
    simpa using ⟨taken_part low (b := r 4 - 256#64) (k := 8) (by region),
      taken_part low (b := r 4 - 248#64) (k := 8) (by region),
      taken_part low (b := r 4 - 320#64) (k := 8) (by region)⟩)).copy
    (taken_part low (b := r 4 - 120#64) (k := 48) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have j1 : readLE m1 (r 4 - 120#64) 8 = 0#64 := by x_fact
  have j2 : readLE m1 (r 4 - 112#64) 8 = 0#64 := by x_fact
  have j3 : readLE m1 (r 4 - 104#64) 8 = 0#64 := by x_fact
  have k1 : readLE m1 (r 4 - 96#64) 8 = 0#64 := by x_fact
  have k2 : readLE m1 (r 4 - 88#64) 8 = 0#64 := by x_fact
  have k3 : readLE m1 (r 4 - 80#64) 8 = 0#64 := by x_fact
  refine (txInputs (g := g) site owns mid1 j1 j2 j3 (by
      change Canonical (readLE m1 (r 4 + -320#64) 8)
      rw [show r 4 + -320#64 = r 4 - 320#64 by bv_omega, back]
      unfold Canonical
      decide)
    (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    (room.after mid1.since (by omega))).bind fun t done => ?_
  rcases done with ⟨ins, rest, d, next, took, at_, tls, t4, t3, forward, mid2, opened, same1,
    same2⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨rest_none none, thrown⟩)
  obtain ⟨pc, w, g2, m2, fs2⟩ := t
  dsimp only at at_ tls t4 t3 forward mid2 opened same1 same2
  subst tls
  have at2 : pc = 2143325#64 := at_.trans (by x_fact)
  subst at2
  have paid : 0 + cost 3 tail rest + 3 * rest.length ≤ 3 * tail.length := by unfold cost; omega
  have l1 : readLE m2 (r 4 - 96#64) 8 = 0#64 := by x_fact
  have l2 : readLE m2 (r 4 - 88#64) 8 = 0#64 := by x_fact
  have l3 : readLE m2 (r 4 - 80#64) 8 = 0#64 := by x_fact
  change w 3 = _ at t3
  have allows : w 3 = 1#64 := t3.trans (by x_fact)
  have env2 := mid2.env
  have first := opened.first
  have last : readLE m2 (r 4 - 112#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    have last : readLE m2 (r 4 - 120#64 + 8#64) 8 =
        d + BitVec.ofNat 64 (104 * ins.val.length) := opened.last
    rwa [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by bv_omega] at last
  have code' := env2.code .readTx
  x_run code'
  by_cases empty : ins.val = []
  · rw [ite_eq_left (by rw [empty]; simp)]
    x_run code'
    rw [empty] at opened
    obtain ⟨i1', i2', i3'⟩ := opened.zeros
    refine (txFlag (g := bits 1#8) site owns room (Nat.le_refl _) mid2 paid (rest_zero next empty)
      i1' (by rwa [show r 4 - 112#64 = r 4 - 120#64 + 8#64 by bv_omega])
      (by rwa [show r 4 - 104#64 = r 4 - 120#64 + 16#64 by bv_omega])
      l1 l2 l3 (by x_fact) (by x_fact)).bind fun t done => ?_
    rcases done with done | ⟨flags, rest', rfl, nonzero, at_, tls, s⟩
    · exact .done done
    obtain ⟨pc, w1, g3, m3, fs3⟩ := t
    dsimp only at at_ tls s
    subst at_ tls
    rw [rest_zero next empty]
    refine ((txSegwit site owns room (Nat.le_refl _) s (by simp at paid; omega)).bind
      (txWitness site owns room (Nat.le_refl _) nonzero)).mono fun _ done => ?_
    rw [rest_zero next empty] at done
    exact done
  · rw [ite_eq_right fun same => opened.full empty same.symm]
    have inPlace2 := mid2.inPlace
    have argument2 := mid2.argument
    x_run code'
    refine leads_pause (known := fun out =>
      Changes [(r 4 - 256#64, 8), (r 4 - 248#64, 8), (r 4 - 320#64, 8)] m2 out ∧
      readLE out (r 4 - 256#64) 8 = r 4 - 96#64 ∧ readLE out (r 4 - 248#64) 8 = r 4 - 120#64 ∧
      readLE out (r 4 - 320#64) 8 = 2143377#64 ∧ ParseHost p lib H fs2 kind v out)
      ⟨by region, by x_fact, by x_fact, by x_fact, env2⟩
      fun m3 ⟨stores2, outPlace3, inPlace3, back3, env3⟩ => ?_
    have mid3 := mid2.called site owns stores2 outPlace3 inPlace3 env3
    have low2 := mid2.since.owned owns.stack
    have step2 := Since.changes (H := H) stores2 (by
      simpa using ⟨taken_part low2 (b := r 4 - 256#64) (k := 8) (by region),
        taken_part low2 (b := r 4 - 248#64) (k := 8) (by region),
        taken_part low2 (b := r 4 - 320#64) (k := 8) (by region)⟩)
    have opened3 := opened.since step2
      (step2.copy (taken_part low2 (b := r 4 - 120#64) (k := 24) (by region))
        (by simpa using ⟨by region, by region, by region⟩))
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨fun y hit => (taken_part owns.stack (b := r 4 - 256#64) (k := 8) (by region)).hit
            (r := (r 4 - 256#64, 8)) hit,
          fun y hit => (taken_part owns.stack (b := r 4 - 248#64) (k := 8) (by region)).hit
            (r := (r 4 - 248#64, 8)) hit,
          fun y hit => (taken_part owns.stack (b := r 4 - 320#64) (k := 8) (by region)).hit
            (r := (r 4 - 320#64, 8)) hit⟩)
    have o1 : readLE m3 (r 4 - 96#64) 8 = 0#64 := by x_fact
    have o2 : readLE m3 (r 4 - 88#64) 8 = 0#64 := by x_fact
    have o3 : readLE m3 (r 4 - 80#64) 8 = 0#64 := by x_fact
    refine (txOutputs (g := minus (d + BitVec.ofNat 64 (104 * ins.val.length)) d) site owns mid3
      opened3 o1 o2 o3 (by
        change Canonical (readLE m3 (r 4 + -320#64) 8)
        rw [show r 4 + -320#64 = r 4 - 320#64 by bv_omega, back3]
        unfold Canonical
        decide) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (room.after mid3.since (by unfold cost at paid ⊢; omega))).bind fun t done => .done ?_
    rcases done with ⟨outs, r2, next2, took2, at_, tls, t4, t3, forward2, mid4, opened4, made,
      same⟩ | ⟨none, thrown⟩
    swap
    · refine .inr ⟨?_, thrown⟩
      rw [rest_legacy next empty, none]
      rfl
    obtain ⟨pc, w2, g3, m4, fs4⟩ := t
    dsimp only at at_ tls t4 t3 forward2 mid4 opened4 made same
    have at3 : pc = 2143377#64 := at_.trans (by x_fact)
    subst at3 tls
    refine .inl ⟨_, r2, _, outs.val, fun time => .legacy ⟨ver, ins, outs, time⟩ empty, rfl, rfl,
      mid4, made_bares opened4, made.away fun _ own => .inl own, ?_, fun time => fits_legacy empty,
      by unfold cost; omega, by omega, t4, forward2⟩
    rw [rest_legacy next empty, next2]
    rfl

end BtcLean.Impl.ISA.X86.Parse
