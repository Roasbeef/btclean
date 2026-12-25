import BtcLean.Impl.ISA.X86.InterpreterReached
import BtcLean.Impl.ISA.X86.InterpreterShift

/-!
  # A loop step that moves one header down on x86-64

  OP_2ROT, OP_PICK and OP_ROLL remove elements from the middle of the stack.
  The code moves each header after them to a lower place. One step clears the
  header that it moves and releases the block of the element that was at the
  lower place. That place is empty after the first steps.

  Checked claims:
  * `Loaded.move`: one step of the loop keeps a valid state.
  * `headerBytes`: the size of some headers from their number.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The code at `loop` moves the header that is `d` bytes above `dst` to `dst`.
It then calls the release of the block that was there. Without a block it
goes on at `skip`. XMM0 is zero at the start of each step. -/
def MoveCode (d loop skip back : Nat) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp dst a0 b0 b1 b2 : Word⦄ ⦃c : Nat⦄ ⦃r : Nat → Word⦄
    ⦃f : Flags⦄, Linked p m → StackRoom p 65760 1856 0 sp →
    UserSpan p.readable dst (d + 24) → UserSpan p.writable dst (d + 24) → r 4 = sp →
    r 3 = dst + word d → r 16 = 0#64 → r 17 = 0#64 → readLE m dst 8 = a0 →
    readLE m (dst + 16#64) 8 = a0 + word c → readLE m (dst + word d) 8 = b0 →
    readLE m (dst + word d + 8#64) 8 = b1 → readLE m (dst + word d + 16#64) 8 = b2 →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 loop, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes ((dst, 24) :: (dst + word d, 24) :: spots sp []) m heap ∧
      (readLE heap dst 8 = b0 ∧ readLE heap (dst + 8#64) 8 = b1 ∧
        readLE heap (dst + 16#64) 8 = b2) ∧
      (readLE heap (dst + word d) 8 = 0#64 ∧ readLE heap (dst + word d + 8#64) 8 = 0#64 ∧
        readLE heap (dst + word d + 16#64) 8 = 0#64) ∧
      if a0 = 0#64 then Reached fs sp r skip heap t ∧ t.regs 16 = 0#64 ∧ t.regs 17 = 0#64
      else Calling sp fs r heap (HeapService.delete).base (evalEntry + BitVec.ofNat 64 back) t ∧
        t.regs 7 = a0 ∧ t.regs 6 = word c)

/-- After the release the code clears XMM0 again. -/
def MoveBack (back skip : Nat) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp : Word⦄ ⦃r g : Nat → Word⦄ ⦃f : Flags⦄, Linked p m →
    r 4 = sp → (∀ j ∈ calleeSaved, r j = g j) →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 back, r, f, m, fs⟩ (fun t =>
      Reached fs sp g skip m t ∧ t.regs 16 = 0#64 ∧ t.regs 17 = 0#64)

/-- The size of some headers in bytes, as the code computes it. -/
theorem headerBytes (n : Nat) : (word n + word n <<< 1) <<< 3 = word (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, Nat.shiftLeft_eq]
  omega

/-- A store to a field of the second object. -/
theorem secondStore {w k : Nat} {a q v : Word} {m heap : Memory} {x : Word × Nat}
    {rs : List (Word × Nat)} (h : Changes (x :: (a + q, w) :: rs) m heap) (o : Word)
    (fit : (o - q).toNat + k ≤ w) :
    Changes (x :: (a + q, w) :: rs) m (storeLE k heap (a + o) v) := by
  have eq : a + o = a + q + (o - q) := by
    rw [BitVec.add_assoc, BitVec.add_comm q, BitVec.sub_add_cancel]
  rw [eq]
  exact h.trans (.store (List.mem_cons_of_mem _ List.mem_cons_self) fit
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) heap v)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base init : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap i q loop skip back : Nat} {last : List UInt8} {rows : List StackRow}
  {vs : List Spare} {g : Nat → Word} {u : State} {post : State → Prop}

/-- One step of the loop. -/
theorem Loaded.move (code : MoveCode (24 * q) loop skip back) (backC : MoveBack back skip)
    (user : (evalEntry + BitVec.ofNat 64 back).toNat < 2 ^ 47)
    (fixed : EvalFixed p H lib S base init fs E)
    (h : Loaded H S base init E mine k u.mem n old room last out cap rows vs [])
    (pos : 0 < q) (le : i + q < rows.length) (site : Reached fs E.sp g loop u.mem u)
    (at_ : g 3 = out + word (24 * (i + q))) (z0 : u.regs 16 = 0#64) (z1 : u.regs 17 = 0#64)
    (df : u.directionFlag = false)
    (next : ∀ v, Loaded H S base init E mine k v.mem n old room last out cap
        ((rows.set i rows[i + q]).set (i + q) noRow) vs [] → Reached fs E.sp g skip v.mem v →
      v.regs 16 = 0#64 → v.regs 17 = 0#64 → v.directionFlag = false → Served p lib post v) :
    Served p lib post u := by
  have body := h.stage.body fixed
  have fits := h.stage.stack.fits
  have ha := h.stage.headers (i := i) (by omega)
  have hb := h.stage.headers le
  have held := h.stage.holds rows[i] (List.getElem_mem _)
  have place : out + word (24 * (i + q)) = out + word (24 * i) + word (24 * q) := by
    rw [Nat.mul_add, ← Counts.add, BitVec.add_assoc]
  have R := body.read i (q + 1) (by omega) (by omega)
  have W := body.write i (q + 1) (by omega) (by omega)
  rw [show 24 * (q + 1) = 24 * q + 24 by omega] at R W
  rw [place] at hb at_
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, top, kept, -⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, heap, keep, new, clear, rest⟩ := code (f := f) (fs := fsU) body.linked
    body.room R W top ((kept 3 (by decide)).trans at_) z0 z1 ha.1 ha.2.2 hb.1 hb.2.1 hb.2.2
  refine .code path ?_
  have dfV := path.direction.trans df
  rw [← place] at keep clear
  have moved := h.shift (os := []) fixed (by omega) le keep (by simp) (by simp) (by simp) new
    (by simpa [HeaderOf, word] using clear)
  by_cases none : rows[i].ptr = 0#64
  · rw [ite_eq_left none] at rest
    obtain ⟨siteV, z0, z1⟩ := rest
    have free : rows[i].blocks = [] := by
      simp [StackRow.blocks, scriptBlocks, held.null.mpr none]
    rw [free] at moved
    exact next v (siteV.mem.symm ▸ moved) ⟨siteV.pc, siteV.tls, siteV.top,
      fun j own => (siteV.kept j own).trans (kept j own), rfl⟩ z0 z1 dfV
  · rw [ite_eq_right none] at rest
    obtain ⟨call, block, count⟩ := rest
    have some : rows[i].cap ≠ 0 := fun eq => none (held.null.mp eq)
    have small := held.small
    rw [StackRow.blocks, blocks_some some] at moved
    refine (moved.calls fixed ((link_changes call).parts (List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_self, .offsets (by decide)⟩))).destroy fixed call dfV user block count
      (by omega) fun z siteZ _ last => ?_
    have linkedZ := fixed.linked.work fixed.ses last.stage.work
    obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
    obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
    dsimp only at *
    subst pcE tlsZ
    obtain ⟨-, x, pathX, siteX, z0, z1⟩ := backC (f := fZ) (fs := fsZ) linkedZ topZ
      fun j own => (keptZ j own).trans (kept j own)
    exact .code pathX (next x (siteX.mem.symm ▸ last) ⟨siteX.pc, siteX.tls, siteX.top, siteX.kept,
      rfl⟩ z0 z1 (pathX.direction.trans dfZ))

end BtcLean.Impl.ISA.X86.Interpreter
