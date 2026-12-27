import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.RV64.WitnessItems
import BtcLean.Impl.ISA.Spend.ScriptPathItems
import BtcLean.Impl.ISA.X86.KeyPathRun
import BtcLean.Impl.ISA.X86.TapPathCheck
import BtcLean.Impl.ISA.X86.TaprootBuildSteady
import BtcLean.Impl.ISA.X86.TreePathEarly

/-!
  # The call of verifyWitnessProgram for a Taproot script path on x86-64

  The witness has a script and a control block, with or without an annex, and
  any number of items before them.

  Checked claims:
  * `TreeGiven.reaches`: every run returns the verdict of the rule to the caller, or it
    comes to the place where the function prepares the engine for the script.
  * `TreeGiven.decides`: if the rule of Script decides the spend before it runs the
    script, every run returns this verdict.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (WitnessHeld)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Wide keptOf lastRow)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Seat contextRun keyLayout touched verify)
open BtcLean.Impl.ISA.X86.WitnessTap (Decided Decides)
open BtcLean.Script.Taproot (stripAnnex)

set_option maxRecDepth 32768

/-- The engine at `vm` spends an output by the script path. The items of the witness are in the
order of the stack, so the last item of the witness is the first one here. A message of the
library has at most `most` bytes. -/
structure TreeGiven (p : Permissions) (vm : Word) (i : Nat) (prog wit : Word)
    (key control script : List UInt8) (inputs : List (List UInt8)) (items : List Item)
    (room most : Nat) (I : Word → Prop) (m : Memory) : Prop where
  /-- The witness and the bytes of the program. -/
  input : WitnessHeld p vm i prog key wit items room I m
  /-- The fields of the engine for the program, with the version one. -/
  names : readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = word key.length ∧
    readLE m (vm + 384) 8 = 1
  /-- The capacity of the program. -/
  large : key.length ≤ (readLE m (vm + 408) 8).toNat ∧ (readLE m (vm + 408) 8).toNat < 2 ^ 63
  /-- The size of the program. -/
  size : key.length = 32
  /-- The fields of the engine up to the hash cache are inputs. -/
  fixed : Span I vm 128
  /-- The rule is active, and no policy flag is set that rejects unknown leaf versions or
  OP_SUCCESS. -/
  flags : readLE m vm 4 &&& 65536 ≠ 0 ∧ readLE m vm 4 &&& 0x60000 = 0
  /-- The version of the script is zero, and the spend is not a P2SH spend. -/
  marks : readLE m (vm + 80) 2 = 0 ∧ readLE m (vm + 82) 1 = 0
  /-- The control block, the script and its inputs, without the annex. -/
  split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs
  /-- The script is shorter than 2 GiB, and the library takes it as a message. -/
  short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
    (Script.Sighash.serializeScriptCode script).length + 1 ≤ most

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {vm prog wit : Word} {i need low less deep e fee most more room : Nat}
  {key control script : List UInt8} {inputs : List (List UInt8)} {items : List Item} {ok : Bool}

/-- The heap that verifyWitnessProgram takes at most before the script runs. -/
def treeCost (H : GoHeap) (fee more : Nat) (control : List UInt8) : Nat :=
  H.charge 72 + earlyCost H fee more control

/-- The state of a call when the function prepares the engine for a tapscript. The witness has
`n` items, and `k` of them are left without the annex. -/
def Reached (p : Permissions) (H : GoHeap) (J : Word → Prop) (vm wit : Word) (n room k size : Nat)
    (cost : Nat) (d : Nat) (s u : State) : Prop :=
  ∃ t o data len cap,
    RV64.WitnessKeyPath.Kept p J s.mem vm wit n k data len cap ∧
    WitnessKeyPath.Filled p H (s.regs 4 - word 384) (s.regs 14) (d - 384) J vm o wit (word room)
      (readLE s.mem (s.regs 4) 8) data len cap n k s.mem t ∧
    WitnessKeyPath.InVerify p H (s.regs 4 - word 384) (s.regs 14) (d - 384) (Joined J vm o) t.mem
      t.mem (Runs (verify + 3438) (s.regs 4 - word 384) (s.regs 14))
      (leafed (readLE s.mem (lastRow wit (k - 1)) 8) (word size)
        (readLE s.mem (lastRow wit (k - 1) + 16) 8) k
        (entered (readLE s.mem (s.regs 4) 8) vm wit (word room))) cost u

/-- Every later call returns the verdict of the rule, or it comes to the leaf hash of the
script. -/
theorem TreeGiven.reaches {J : Word → Prop} {d : Nat} {first : Memory} {s : State}
    {post : State → Prop}
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (build : BuildTools p lib H deep I m e fee most) (tree : TreeTools p lib H I m e fee most)
    (leaf : LeafTools p lib H less more I m) (cached : writerAssert.Cached p H s.mem)
    (stack : 8 ≤ e ∧ e + 936 ≤ need ∧ 744 + less ≤ need) (same : ∀ x, I x → J x ∧ s.mem x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE s.mem (vm + word off) 8 = readLE m (vm + word off) 8)
    (enter : GoEnter p H d 40 verify btcdAMD64VerifyWitnessProgram J first s) (depth : need ≤ d)
    (own : Seat p H ⟨s.regs 4, d, 40⟩ J vm s.mem)
    (entry : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word items.length ∧
      s.regs 7 = word room)
    (left : treeCost H fee more control ≤ H.room s.mem)
    (ended : ∀ u ok, earlyVerdict key control script = some ok →
      Decided p H vm (treeCost H fee more control) (ok = true) J s u → Served p lib post u)
    (runs : ∀ u, earlyVerdict key control script = none →
      Reached p H J vm wit items.length room
        (stripAnnex (items.map Item.bytes).reverse).length script.length
        (earlyCost H fee more control) d s u → Served p lib post u) :
    Served p lib post s := by
  have move : ∀ x, I x → J x ∧ s.mem x = m x := same
  have input := h.input.steady same
  have back : ∀ x, I x → s.mem x = m x := fun x mem => (same x mem).2
  have fixed : ∀ {n : Nat} (off : Nat), off + n ≤ 128 →
      readLE s.mem (vm + word off) n = readLE m (vm + word off) n := fun off fits =>
    ISA.Taproot.read_kept back (h.fixed.field off _ fits)
  have flags : readLE s.mem vm 4 = readLE m vm 4 := by
    have k := fixed (n := 4) 0 (by decide)
    rwa [show vm + word 0 = vm from BitVec.add_zero _] at k
  have long : (items.map Item.bytes).reverse.length = items.length := by simp
  obtain ⟨two, le, at1, at2⟩ := split_items h.split
  rw [long] at le
  have few := input.small
  have rows := input.witness.table
  -- The last item of the witness, and the items that the rule reads.
  have item1 := input.witness.item at1
  have item2 := input.witness.item at2
  obtain ⟨final, lastSome⟩ : ∃ final, (items.map Item.bytes).reverse[items.length - 1]? =
      some final := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have wide {a : Word} {bytes : List UInt8}
      (s' : SliceAt (fun x => p.readable x ∧ J x) s.mem a bytes) :
      SliceAt (fun x => p.readable x ∧ Wide J vm x) s.mem a bytes :=
    ⟨s'.size, s'.room, s'.span.mono fun x h => ⟨h.1, .inl h.2⟩, s'.bytes⟩
  obtain ⟨annex, len, cap, kept⟩ := keptOf (p := p) (I := J) (m := s.mem) (vm := vm) (wit := wit)
    (witness := (items.map Item.bytes).reverse) (by omega)
    (by rw [List.getLast?_eq_getElem?, long, lastSome]) (by
      rw [long]
      exact wide (input.witness.item lastSome).1)
  rw [long] at kept
  have row2 : lastRow wit ((stripAnnex (items.map Item.bytes).reverse).length - 1) =
      wit + word (24 * ((stripAnnex (items.map Item.bytes).reverse).length - 2)) := by
    rw [lastRow, Nat.sub_sub]
  generalize (stripAnnex (items.map Item.bytes).reverse).length = k
    at two le item1 item2 kept row2 runs
  have held : SliceAt (fun x => p.readable x ∧ Wide J vm x) s.mem (vm + 392) key := by
    have cap : readLE s.mem (vm + 408) 8 = readLE m (vm + 408) 8 := words 408 (by decide)
    have held := Loop.slice_held (cap := readLE s.mem (vm + 408) 8) input.bytes.1 input.bytes.2
      (by rw [cap]; exact h.large)
    refine wide (held.at_ ((words 392 (by decide)).trans h.names.1) ?_ ?_)
    · rw [show vm + 392 + 8 = vm + word 400 by rw [BitVec.add_assoc]; rfl]
      exact (words 400 (by decide)).trans h.names.2.1
    · rw [show vm + 392 + 16 = vm + 408 by rw [BitVec.add_assoc]; rfl]
  have fits : 384 + (d - 384) ≤ d := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := keyLayout) (d := d - 384)
    (rs := [(vm + 424#64, 8)]) enter fits (by decide)
  have frame : GoFrame p H ⟨sp, d - 384, 424⟩ (s.regs 14) J s.mem s.mem := b.kept.frame.rebase
  have own1 : Seat p H ⟨sp, d - 384, 424⟩ J vm s.mem := by
    subst down
    exact own.callee enter.frame (k := 384) fits (by dsimp only; omega)
  have link : readLE s.mem (sp + 384) 8 = readLE s.mem (s.regs 4) 8 :=
    b.kept.holds _ (List.mem_singleton_self _)
  unfold treeCost at left ended
  refine contextRun (code.steady move) (build.steady move) run frame cached own1
    (by omega) link entry
    ⟨(words 392 (by decide)).trans h.names.1, (words 400 (by decide)).trans
      (h.names.2.1.trans (by rw [h.size]; rfl))⟩ input.some.1
    ((words 384 (by decide)).trans h.names.2.2) ((fixed 82 (by decide)).trans h.marks.2)
    (by rw [flags]; exact h.flags.1) rows (by omega) kept (by omega) fun t o filled => ?_
  refine earlyRuns filled own1 (code.steady move) (tree.steady move) (leaf.steady move)
    ⟨two, by omega⟩ enter.canonical (by omega) (by rw [flags]; exact h.flags.2)
    ((fixed 80 (by decide)).trans h.marks.1)
    ⟨by have := rows.1; omega, fun q lt => rows.2 q (by omega)⟩ held (wide item1.1)
    (wide (by rw [row2]; exact item2.1)) item1.2 (by rw [row2]; exact item2.2) h.short.1 h.size
    h.short.2 left (fun u v verdict passed => ?_)
    fun u none_ reached => ?_
  · obtain ⟨back, effect, done⟩ := passed
    have kept : Stage p H keyLayout [(vm + 424#64, 8)] sp (s.regs 14) (d - 384) J first s.mem []
        (H.charge 72 + earlyCost H fee more control) u.mem := by
      refine ⟨⟨b.kept.frame.after effect fun x mem q one => ?_, .refl, List.forall_mem_nil _,
        List.forall_mem_nil _⟩, effect⟩
      simp only [touched, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · have := own1.apart x mem
        dsimp only
        bv_omega
      · simpa [word] using frame.spare (l := 0) (n := 384) (by dsimp only; omega) x mem
      exact frame.spare (l := 392) (n := 32) le_rfl x mem
    have ⟨done1, done2⟩ := close kept back
    exact ended u v verdict (.passed done1 done2 done)
  · subst down
    exact runs u none_ ⟨t, o, annex, len, cap, kept, filled, reached⟩

/-- Every later call returns the verdict of the rule. -/
theorem TreeGiven.decides
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m)
    (early : earlyVerdict key control script = some ok)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (build : BuildTools p lib H deep I m e fee most) (tree : TreeTools p lib H I m e fee most)
    (leaf : LeafTools p lib H less more I m)
    (cached : ∀ heap, low ≤ H.room heap → writerAssert.Cached p H heap)
    (stack : 8 ≤ e ∧ e + 936 ≤ need ∧ 744 + less ≤ need) :
    Decides p lib H vm wit need items.length room low (treeCost H fee more control) (ok = true)
      I m := by
  intro J d first s same words enter depth own entry some_ left
  refine h.reaches code build tree leaf (cached _ some_) stack same words enter depth own entry left
    (fun u v verdict done => ?_) fun u none_ _ => ?_
  · rw [early] at verdict
    cases verdict
    exact .done done
  · rw [early] at none_
    cases none_

end BtcLean.Impl.ISA.X86.WitnessTree
