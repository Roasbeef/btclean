import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Finish
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Saved
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Site

/-!
# The end of `UpdateCoins` on x86-64

The last step of the function is a jump to `AddCoins`, which returns to the caller of
`UpdateCoins`.

Checked claims:

* `updateEnd`: the function gives back its frame and adds the coins of the outputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HandingOver UndoMade madePoint putFirst spendRoom updateRoom
  taken_part Through Spread putRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins coins' : UtxoSet}
  {F F' G : List (Word × Nat)} {spent height : Nat} {m heap : Memory}

/-- A name for the registers. -/
private theorem named {pc : Word} {post : State → Prop}
    (k : ∀ w, w = u → Leads p lib ⟨pc, w, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, heap, fs⟩ post := k u rfl

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem updateEnd (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (add : AddsCoins V lib fs m) (site : UpdateSite V r tx coins height F m)
    (saved : UpdateSaved p fs r m heap)
    (now : HandingOver V (updateRanges r) (r 6) coins' F m spent F' G heap)
    (few : spent ≤ spendRoom V tx.body.inputs.val.length)
    (undo : UndoMade (user p) H (r 2) tx coins G heap)
    (rule : putFirst coins' tx height tx.body.outputs.val.length =
      coins.applyCore (tx.blockProvenance height) tx.body)
    (fresh : ¬tx.Coinbase → ∀ i < tx.body.outputs.val.length,
      coins'.lookup (madePoint tx i) = none)
    (u4 : u 4 = r 4 - 120#64) (u3 : u 3 = r 7) (u14 : u 14 = r 6)
    (u8 : (u 8).setWidth 32 = (r 1).setWidth 32) (df : Forward u) :
    Leads p lib ⟨coreAMD64UpdateCoinsBase + 614#64, u, g, heap, fs⟩
      (UpdateBack V r f fs tx coins height F m) := by
  have stack := site.stack
  have link := site.link
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨back, s15, s14, s13, s12, s5, s3, sg, code⟩ := id saved
  have code' := code .updateCoins
  replace now := fun _ : Unit => now
  x_run code' 6953440
  x_run code' 6953440
  refine named fun w regs => ?_
  have w1 : (w 1).setWidth 8 = 0#8 := by subst regs; simp [put]
  have w2 : ((w 2).setWidth 32).setWidth 64 = BitVec.ofNat 64 height := by
    subst regs
    simp only [↓readPut]
    rw [u8]
    simpa using site.tall
  have w4 : w 4 = r 4 := by subst regs; x_fact
  have w6 : w 6 = r 7 := by subst regs; x_fact
  have w7 : w 7 = r 6 := by subst regs; x_fact
  have wkept : Keeps Wide.saved w r := by subst regs; x_keeps
  have wdf : Forward w := by subst regs; x_fact
  clear regs u4 u3 u14 u8 df
  have mine := (now ()).mine _ (.head _)
  have low : Part (r 4 - 4760#64, 4760) (r 4 - 65704#64, 65712) := by region
  have whole : Part (r 4 - 4760#64, 4768) (r 4 - 65704#64, 65712) := by region
  have away (q : Word × Nat) (mem : q ∈ F' ++ G) : Apart q (r 4 - 4760#64, 4768) :=
    ((now ()).away _ (.head _) q mem).mono_right whole
  have headerAway := (now ()).away (r 2, 24) (.tail _ (.head _))
  have headerMine := (now ()).mine (r 2, 24) (.tail _ (.head _))
  have call : PutSite V w tx coins' height F' heap := by
    refine ⟨?_, wdf, ?_, ?_, ?_, ?_, by rw [w7]; exact (now ()).view,
      by rw [w6]; exact site.object.frozen (now ()).same, w2, site.high, w1, site.count,
      site.short, site.amounts, fresh,
      w7 ▸ (now ()).room site.room (by unfold updateRoom; omega)⟩
    · rw [w4, back]
      exact link
    · rw [w4]
      region
    · rw [w4]
      exact top
    · rw [w4]
      exact taken_part mine whole
    · rw [w4]
      exact fun q mem => away q (List.mem_append_left _ mem)
  refine handed_tail (q := w) (pc' := coreAMD64AddCoinsBase) (qs := F' ++ [(w 4 - 4760#64, 4760)])
    (out' := fun _ last => (Through H (V.room (w 7)) F' [(w 4 - 4760#64, 4760)]
      (putRoom V tx.body.outputs.val.length) heap last ∧ ∃ F'', Spread H heap F' F'' ∧
        V.holds (w 7) (putFirst coins' tx height tx.body.outputs.val.length) F'' last) ∧
          Frozen (user p) heap last)
    (((leads_addCoins host code cover (add.frozen (now ()).same) call).frozen keep).mono
      fun _ ⟨⟨back, keeps, done⟩, same⟩ => ⟨back, keeps, done, same⟩)
    (by rw [w4, back]) w4 wkept fun regs last _ ⟨⟨step, F'', grown, view⟩, same⟩ => ?_
  rw [w4, w7] at step
  rw [w7, rule] at view
  have next := ((now ()).move (B := []) step same (by rwa [List.append_nil]) view (fun q mem =>
    ⟨_, List.mem_append_right _ (.head _), by
      obtain rfl := List.mem_singleton.mp mem
      exact low⟩) undo.taken (by simp)).less (k := updateRoom V tx) (by
      unfold updateRoom
      omega)
  rw [List.append_nil] at next
  have header : Copy heap last (r 2) (r 2) 24 := step.copy headerMine fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact headerAway q (List.mem_append_left _ mem)
    · obtain rfl := List.mem_singleton.mp mem
      exact site.gap.mono low
  refine ⟨next.step.keeps, next.step, F'', G, next.grown, next.view,
    undo.through step header (fun g mem q inside => ?_), next.gap⟩
  rcases List.mem_append.mp inside with inside | inside
  · exact (now ()).gap g mem q inside
  · obtain rfl := List.mem_singleton.mp inside
    exact ((away g (List.mem_append_right _ mem)).mono_right
      (show Part (r 4 - 4760#64, 4760) (r 4 - 4760#64, 4768) by region)).symm

end BtcLean.Impl.ISA.X86.Chain
