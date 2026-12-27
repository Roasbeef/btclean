import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.LeafCommitRun
import BtcLean.Impl.ISA.RV64.SigHashesScan

/-!
  # The comparison of a hash with zero in newTxSigHashes on RV64

  An outpoint with the index 0xffffffff is null if its hash is zero. The Go
  runtime compares the copy of the hash with 32 zero bytes.

  Checked claims:
  * If the comparison returns a nonzero byte, all four words of the hash are zero.
  * The function reads its registers again after the call.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (memEqualAny vectorFlag)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g o link tx ptr len cap table n v0 v1 : Word}
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {w : Nat → Word}

/-- The linked comparison routine, its trampoline and the byte that says that
the processor has no vector instructions. -/
structure Compares (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- The trampoline. -/
  jump : Linked p I start (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
  /-- The routine. -/
  equal : Linked p I start (btcdRV64MemEqualBase, btcdRV64MemEqual)
  /-- The flag of the processor. -/
  vector : Constant p I start (vectorFlag, #[0])

/-- The parts serve a callee with more inputs. -/
theorem Compares.widen {J : Word → Prop} {m : Memory} {A : StackArea} (h : Compares p I start)
    (f : GoFrame p H A g I start m) : Compares p (fun x => I x ∨ J x) m where
  jump := h.jump.widen f
  equal := h.equal.widen f
  vector := h.vector.widen f

/-- The comparison tells whether the hash is zero. -/
theorem scanEqual (code : Compares p I start) {l : Fields} {pc : Word}
    (h : Filling p H sp g depth I start o btcdRV64MemEqualTrampolineBase l [] cost s)
    (left : ∀ f ∈ quad 172 w, f ∈ l) (right : ∀ f ∈ quad 106 (fun _ => 0), f ∈ l)
    (ret : s.regs 1 = pc) (even : pc &&& ~~~1 = pc)
    (r10 : s.regs 10 = sp + word 172) (r11 : s.regs 11 = sp + word 106)
    (r12 : s.regs 12 = word 32) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o pc l [] cost u ∧ (u.regs 10 = 0 ∨ u.regs 10 = 1) ∧
        (u.regs 10 = 1 → ∀ i, i < 4 → w i = 0) := by
  refine CheckedArrives.next (from_pc h.pc (hopEqual code.jump s.mem s.regs
    h.seat.locals.frame.same)) fun x ⟨xpc, regs, xm⟩ => ?_
  have hx := h.goto (b := btcdRV64MemEqualBase) ⟨xpc, (regs 2 (by decide)).trans h.stack,
    (regs 27 (by decide)).trans h.thread⟩ xm
  have frame := hx.seat.locals.frame
  have x1 := (regs 1 (by decide)).trans ret
  have flag := code.vector.now frame
  have view (off : Nat) (fits : off + 32 ≤ 320) : Span p.readable (sp + word off) 32 :=
    frame.held.high frame.held.read (by dsimp only; exact fits)
  have compared := (memEqualAny (m := x.mem) (r := x.regs) (code.equal.now frame) code.equal.1
    (n := 32) (by decide) (view 172 (by decide)) (view 106 (by decide))
    (by simpa using code.vector.1.2 0 (by decide)) (by simpa using flag 0 (by decide))
    ((regs 10 (by decide)).trans r10) ((regs 11 (by decide)).trans r11)
    ((regs 12 (by decide)).trans r12) (by rw [x1]; exact even)).arrives
  refine CheckedArrives.next (from_pc hx.pc compared) fun y ⟨ypc, y2, y27, ym, bit, same⟩ => ?_
  refine ⟨y, .refl, hx.goto ⟨ypc.trans x1, y2.trans hx.stack, y27.trans hx.thread⟩ ym, bit,
    fun one i small => ?_⟩
  have all := same.mp one
  have a := quad_words (o := 172) (fun f mem => hx.know f (left f mem)) i small
  have b := quad_words (o := 106) (fun f mem => hx.know f (right f mem)) i small
  rw [← a]
  refine Eq.trans (sameWord fun j lt => ?_) b
  rw [BitVec.add_assoc, BitVec.add_assoc (sp + word 106), word, word, ← BitVec.ofNat_add]
  exact all (8 * i + j) (by omega)

/-- The low byte of a low byte. -/
theorem lowByte (v : Word) : v &&& 0xff &&& 0xff = v &&& 0xff := by bv_decide

/-- After the comparison the function reads its registers again. -/
theorem scanReload (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 274)
      (askedFields link tx ptr len cap o table n v0 v1 k ++ quad 172 w) [] cost s) :
    CheckedArrives p s fun u =>
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 296) k v0 v1 u ∧
        u.regs 5 = s.regs 10 := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 264) 8 = table + word (8 * k) := h.know (264, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 216) 8 = n := h.know (216, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 304) 8 = len := h.know (304, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 296) 8 = ptr := h.know (296, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 208) 8 = word k :=
    h.know (208, 8, _) (.tail _ (.tail _ (.tail _ (.head _))))
  have a5 : readLE s.mem (sp + 138) 1 = v1 &&& 0xff := h.know (138, 1, _) (by simp)
  have a6 : readLE s.mem (sp + 139) 1 = v0 &&& 0xff := h.know (139, 1, _) (by simp)
  have a7 : readLE s.mem (sp + 272) 8 = o := h.know (272, 8, _) (by simp)
  rv_until text ex 296
  simp only [h.stack, a0, a1, a2, a3, a4, a5, a6, a7]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
    h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨(h.forget (fun f mem => List.mem_append_left _ (List.mem_append_right _ mem))
      fun _ h => h).goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, lowByte _, lowByte _⟩⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.SigHashes
