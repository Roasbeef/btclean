import BtcLean.Impl.ISA.X86.LeafHashRun
import BtcLean.Impl.ISA.X86.TreePathLeaf

/-!
  # verifyWitnessProgram hashes the leaf of a tapscript on x86-64

  If the rule of Script does not decide a script path before its script runs,
  verifyWitnessProgram prepares the engine for the script. First it computes
  the leaf hash, which the signatures of the script commit to.

  Checked claims:
  * The function calls tapLeafHash with the leaf version 0xc0 and the script.
  * After the call the leaf hash is at the bottom of the frame.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (leafCost)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn TreeTools leafRun zeroAdd addZero)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g data len room : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {script : List UInt8} {post : State → Prop}

/-- The leaf version, as the code loads it. -/
private theorem leaf_kind : UInt8.ofBitVec ((BitVec.zeroExtend 64
    (BitVec.truncate 32 (4294967232 : Word))).truncate 8) = 0xc0 := by decide

/-- The function asks for the leaf hash of the script. -/
theorem leafAsk (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3438) sp g) l cost s)
    (a0 : (216, 8, data) ∈ l) (a1 : (144, 8, len) ∈ l) (a2 : (160, 8, room) ∈ l)
    (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Calls btcdAMD64TapLeafHashBase (verify + 3472) sp g)
        l cost u ∧ UInt8.ofBitVec ((u.regs 0).truncate 8) = 0xc0 ∧ u.regs 3 = data ∧
        u.regs 1 = len ∧ u.regs 7 = room := by
  have w0 : readLE s.mem (sp + 216) 8 = data := h.know _ a0
  have w1 : readLE s.mem (sp + 144) 8 = len := h.know _ a1
  have w2 : readLE s.mem (sp + 160) 8 = room := h.know _ a2
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, w0, w1, w2]
  refine ⟨h.get user (q := 216) (k := 8) (by decide), h.get user (q := 144) (k := 8) (by decide),
    h.get user (q := 160) (k := 8) (by decide), Taproot.below user h.locals.frame deep,
    by dsimp only; decide, _, .refl, ?_⟩
  suffices at_ : Enters btcdAMD64TapLeafHashBase (verify + 3472) sp g s.mem _ from
    ⟨.asked h.locals deep at_ (by decide), leaf_kind, rfl, rfl, rfl⟩
  exact enters% run

/-- After the call the leaf hash is in the result area. -/
theorem leafKnown (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (tools : TreeTools p lib H I start e fee most)
    (h : InVerify p H sp g depth I start first (Runs (verify + 3438) sp g) l cost s)
    (a0 : (216, 8, data) ∈ l) (a1 : (144, 8, word script.length) ∈ l) (a2 : (160, 8, room) ∈ l)
    (deep : 8 ≤ e ∧ e + 144 ≤ depth) (avoid : Avoid l [(0, 64)] 424)
    (span : Span (fun x => p.readable x ∧ I x) data script.length)
    (bytes : RV64.Deletion.Stored data script start)
    (fits : script.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (short : (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (left : cost + leafCost H fee ≤ H.room first)
    (next : ∀ t, InVerify p H sp g depth I start first (Runs (verify + 3472) sp g) l
      (cost + leafCost H fee) t →
      ShaReply.argument t.mem sp 32 = Script.Taproot.tapLeafHash 0xc0 script →
      Served p lib post t) : Served p lib post s := by
  refine .block (leafAsk user code h a0 a1 a2 (by omega)) fun t ⟨ht, t0, t3, t1, t7⟩ => ?_
  have inner := ht.locals.frame
  have grown := ht.locals.effect.grown.room
  have held : SliceReg (fun x => p.readable x ∧ I x) start data (word script.length) room
      script := Loop.slice_held span bytes fits
  refine (leafRun (D := depth) (v := 0xc0) (code := script) (tools.now inner) ht.run
    (inner.enter (d := depth) (top := 64) (Nat.le_refl _) (by dsimp only; decide)).rebase
    ht.locals.cached (by omega) t0 ?_ short (by omega)).bind fun u ⟨back, hash, effect⟩ => ?_
  · rw [t3, t1, t7]
    exact held.arg inner (Nat.le_refl _) (by dsimp only; decide)
  have hu := ht.answer back effect avoid (by decide) (by decide)
  exact next u hu hash

end BtcLean.Impl.ISA.X86.WitnessTree
