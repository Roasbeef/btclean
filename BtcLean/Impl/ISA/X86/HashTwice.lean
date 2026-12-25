import BtcLean.Crypto.Sha256
import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.DigestMoves
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.HashRoutine

/-!
  # chainhash.DoubleHashH on x86-64

  The function calls Sum256 on its argument and again on the digest. Both calls
  leave their result at the start of the frame.

  Checked claims:
  * If Sum256 is a hash routine for SHA-256, then the function is one for double
    SHA-256. It needs 136 more bytes of stack.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The frame of the function. Its result and its spilled arguments use 56
bytes. -/
private abbrev twice : Layout := ⟨128, 56⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start first m : Memory}
  {depth d fee cost : Nat} {sp g link : Word} {s u : State} {l : Fields} {post : State → Prop}
  {digest : List UInt8}

/-- A vector store to the result slots, which hold no known word. -/
private theorem wipes {pc base fs w w' : Word} {r : Nat → Word} {f : Flags}
    {code : Array (BitVec 8)} (user : Canonical p)
    (h : Kept p H twice sp g depth I start first l cost m) (text : Linked p I start (base, code))
    (off : Nat) (low : 136 ≤ off) (high : off + 16 ≤ 192) (one : Avoid l [(off, 8)] 192)
    (two : Avoid l [(off + 8, 8)] 192)
    (run : ∀ q, Kept p H twice sp g depth I start first l cost q →
      BtcLean.Impl.Btcd.RiscV.Text.Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) 16 ∧ CheckedArrives p ⟨pc, r, f,
      BtcLean.Impl.Btcd.RiscV.storeLE 8 (BtcLean.Impl.Btcd.RiscV.storeLE 8 m (sp + word off) w)
        (sp + word (off + 8)) w', fs⟩ post := by
  refine ⟨h.grant user off 16 high, ?_⟩
  have next := (h.save (w := w) off 8 one (.inr ⟨low, by dsimp only [Layout.top]; omega⟩)
    rfl).forget (l' := l) fun _ => List.mem_cons_of_mem _
  exact (Kept.spill user next text (off + 8) 8 two
    (.inr ⟨by dsimp only; omega, by dsimp only [Layout.top]; omega⟩) run).2

/-- The function clears its result and calls Sum256 on its argument. -/
private theorem twice_opens (h : Kept p H twice sp g depth I start first [(128, 8, link)] 0 s.mem)
    (code : Linked p I start (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs btcdAMD64DoubleHashHBase (sp + word 128) g s) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H twice sp g depth I start first [(128, 8, link)] 0 m ∧
      Enters btcdAMD64Sha256Base (btcdAMD64DoubleHashHBase + word 48) sp g m u ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 128 120 [(128, 8, link)]
  go_spill user code h text 168 8
  go_step text run []
  refine wipes user h code 136 (by decide) (by decide) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) fun _ h text => ?_
  go_step text run []
  refine wipes user h code 152 (by decide) (by decide) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) fun _ h text => ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The function copies the first digest within its frame and calls Sum256 on
the copy. -/
private theorem twice_again
    (h : Kept p H twice sp g depth I start first [(128, 8, link)] cost s.mem)
    (code : Linked p I start (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (btcdAMD64DoubleHashHBase + word 48) sp g s)
    (found : HoldsDigest sp 32 digest s.mem) : CheckedArrives p s fun u => ∃ m,
      Kept p H twice sp g depth I start first [(128, 8, link)] cost m ∧
      Enters btcdAMD64Sha256Base (btcdAMD64DoubleHashHBase + word 87) sp g m u ∧
      u.regs 0 = sp + word 56 ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 ∧
      HoldsDigest (sp + word 56) 32 digest m := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  have c := ArrayCopy.inner (a := 0) (b := 56) (wide := 32) (L := twice) user h
    (BitVec.add_zero sp).symm (by decide) (by decide) (by decide) (of_decide_eq_true rfl)
  refine c.begins code (gap := 16) rfl (by decide) rfl rfl rfl (by rw [BitVec.add_assoc]; rfl)
    fun _ half text => ?_
  go_step text run []
  refine c.ends code (gap := 16) rfl (by decide) half rfl (by rw [BitVec.add_assoc]; rfl) rfl
    (by rw [BitVec.add_assoc]; rfl) fun _ h _ same text => ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl,
    fun i lt => (same i lt).trans (found i lt)⟩

/-- The function copies the second digest to its result and returns. -/
private theorem twice_last (h : Kept p H twice sp g depth I start first [(128, 8, link)] cost s.mem)
    (code : Linked p I start (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (btcdAMD64DoubleHashHBase + word 87) sp g s)
    (found : HoldsDigest sp 32 digest s.mem) : CheckedArrives p s fun u =>
      Runs link (sp + word 136) g u ∧
      Kept p H twice sp g depth I start first [(128, 8, link)] cost u.mem ∧
      HoldsDigest (sp + word 136) 32 digest u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  have c := ArrayCopy.inner (a := 0) (b := 88) (wide := 32) (L := twice) user h
    (BitVec.add_zero sp).symm (by decide) (by decide) (by decide) (of_decide_eq_true rfl)
  refine c.begins code (gap := 16) rfl (by decide) rfl rfl rfl (by rw [BitVec.add_assoc]; rfl)
    fun _ half text => ?_
  go_step text run []
  refine c.ends code (gap := 16) rfl (by decide) half rfl (by rw [BitVec.add_assoc]; rfl) rfl
    (by rw [BitVec.add_assoc]; rfl) fun _ h _ same text => ?_
  go_step text run []
  have c := ArrayCopy.inner (a := 88) (b := 136) (wide := 32) (L := twice) user h
    rfl (by decide) (by decide) (by decide) (of_decide_eq_true rfl)
  refine c.begins code (gap := 16) rfl (by decide) rfl rfl (by rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc]; rfl) fun _ half text => ?_
  go_step text run []
  refine c.ends code (gap := 16) rfl (by decide) half (by rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc]; rfl) fun _ h _ same' text => ?_
  have ret := known% h 128 8 link
  go_step text run []
  exact ⟨h.get user 120 8 (by decide), h.get user 128 8 (by decide),
    by rwa [show readLE _ (sp + 128#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, h,
    fun i lt => (same' i lt).trans ((same i lt).trans (found i lt))⟩

/-- A call of Sum256 for the bytes at the offset 56 of the frame. -/
private theorem twice_call {ret : Word}
    (sum : ∀ J m, HashRoutine p lib H J m (btcdAMD64Sha256Base, btcdAMD64Sha256) 32 d fee
      Sha256.sha256)
    (h : Kept p H twice sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64Sha256Base ret sp g m u)
    (text : Linked p I start (btcdAMD64Sha256Base, btcdAMD64Sha256)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (at0 : u.regs 0 = sp + word 56) (at3 : u.regs 3 = 32)
    (at1 : u.regs 1 = 32) (long : digest.length = 32)
    (found : HoldsDigest (sp + word 56) 32 digest m) (room : cost + fee ≤ H.room first)
    (avoid : Avoid l [(0, 56)] 192)
    (next : ∀ t, Runs ret sp g t →
      Kept p H twice sp g depth I start first l (cost + fee) t.mem →
      HoldsDigest sp 32 (Sha256.sha256 digest) t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have pushed := h.frame.push (ret := ret) some'
  have hidden := at_.hidden h.frame some'
  have enter := at_.enter h.frame text deep (slots := 64) (by decide) canonical
  have fits : 56 + 32 ≤ (⟨sp, depth, twice.top⟩ : StackArea).top := show 56 + 32 ≤ 192 by decide
  have inner := pushed.nest 56 32 (k := 8) (d := d) (top := 64) deep (by decide) fits (by decide)
  rw [← at_.2] at inner
  have here : (⟨sp - word 8, d, 64⟩ : StackArea) = ⟨u.regs 4, d, 64⟩ := by rw [at_.1.stack]; rfl
  dsimp only at inner
  rw [here, ← at_.1.thread] at inner
  have near := (Near.span (h.frame.held.high h.frame.held.read (off := 56) (n := 32) fits))
  refine (sum _ _ u digest ⟨enter.run, enter.loaded, enter.canonical, inner⟩
    (by rw [at3, long]; rfl) (by rw [at1, long]; decide) (by rw [at1]; decide) ?_
    (fun i hi => ?_) (by omega) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, digest, effect⟩ => ?_
  · rw [at0, long]
    exact .input inner (h.frame.held.high h.frame.held.read fits) (near.mono fun _ => .inr)
  · rw [at0, hidden.kept _ ((h.frame.slot fits).2 i (long ▸ hi)) nofun, found i (long ▸ hi),
      List.getD_eq_getElem _ _ hi]
  exact next t (at_.back back) (h.called at_ some' effect avoid (by decide)) (at_.up ▸ digest)

/-- The function is a hash routine for double SHA-256. -/
theorem twice_routine (user : Canonical p)
    (sum : ∀ J m, HashRoutine p lib H J m (btcdAMD64Sha256Base, btcdAMD64Sha256) 32 d fee
      Sha256.sha256)
    (inner : Linked p I start (btcdAMD64Sha256Base, btcdAMD64Sha256))
    (code : Linked p I start (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH)) :
    HashRoutine p lib H I start (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH) 32 (d + 136)
      (fee + fee) Sha256.sha256d := by
  intro s bytes enter at3 fits legal source stored short room
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := twice) (rs := []) (d := d + 8) enter
    (by dsimp only; omega) (by decide)
  have source : Source p H ⟨sp, d + 8, twice.top⟩ s.mem (s.regs 0) bytes.length := by
    rw [← down]
    exact source.callee enter.frame.held (by dsimp only; omega) (show 192 ≤ 128 + 64 by decide)
  refine .block (twice_opens b.kept code user (by omega) run) fun u ⟨m, h, at1, u0, u3, u1⟩ => ?_
  refine h.digest (sum _ _) at1 inner (by omega) (by decide) u0 (u3.trans at3) u1 ⟨fits, legal⟩
    short (h.source source) (fun i hi => (h.same source i hi).trans (stored i hi)) (by omega)
    (of_decide_eq_true rfl) (by decide) fun t run k found => ?_
  have long (x : List UInt8) : (Sha256.sha256 x).length = 32 := Sha256.sha256_length x
  refine .block (twice_again k code user (by omega) run found)
    fun u ⟨m, h, at2, u0, u3, u1, found⟩ => ?_
  refine twice_call sum h at2 inner (by omega) (by decide) u0 u3 u1 (long _) found (by omega)
    (of_decide_eq_true rfl) fun t run k found => ?_
  refine .block (twice_last k code user enter.canonical run found)
    fun u ⟨run, k, found⟩ => .done ?_
  have ⟨back, effect⟩ := close (b.turn k) run
  refine ⟨back, ?_, by simpa using effect⟩
  have up : s.regs 4 + 8 = sp + word 136 := by
    rw [← down, show word 136 = word 128 + 8 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [up]
  exact found

end BtcLean.Impl.ISA.X86.Digest
