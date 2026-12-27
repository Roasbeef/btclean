import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptStart

/-!
# The key of the script cache

The cache holds a hasher that has taken 64 bytes of a secret value. The function copies the hasher
into its frame and adds the hash of the transaction with witness data and the flags. The digest is
the key of this transaction.

Checked claims:

* `leads_scriptKey`: the function writes the key into its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (Buffered argument_blocks)
open BtcLean.Script (Flags)
open CoreSpend (Data)
open ShaReply (argument)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r : Nat → Word} {cell : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m : Memory}
  {secret : List UInt8}

/-- The 4 bytes of the flags. -/
def flagBytes (flags : Flags) : List UInt8 :=
  List.ofFn fun i : Fin 4 => UInt8.ofBitVec ((flagArgument flags >>> (8 * i.val)).setWidth 8)

/-- The key of a transaction in the script cache. -/
def scriptKey (secret : List UInt8) (tx : Tx) (flags : Flags) : List UInt8 :=
  Sha256.sha256 (secret ++ tx.wtxid.bytes ++ flagBytes flags)

private theorem spells_flags {a : Word}
    (h : readLE m a 4 = BitVec.setWidth 64 ((flagArgument flags).setWidth 32)) :
    Spells a (flagBytes flags) m := fun i lt => by
  have four : i < 4 := by simpa [flagBytes] using lt
  simp only [flagBytes, List.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  rw [← readLE_byte m a (by decide : (4 : Nat) ≤ 8) four, h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show 8 * i + j < 64 by omega, show 8 * i + j < 32 by omega]

/-- Changes inside a range that can be written keep what cannot be written. -/
theorem frozen_inside {heap : Memory} {rs : List (Word × Nat)} {s : Word × Nat}
    (changes : Changes rs m heap) (part : ∀ q ∈ rs, Part q s) (own : Span p.writable s.1 s.2) :
    Frozen p m heap := fun x fixed => changes x fun q mem => Nat.not_lt.mp fun hit => by
  obtain ⟨i, lt, rfl⟩ := Hits.offset (r := s) (part q mem x hit)
  exact fixed (own.2 i lt)

/-- The function has computed the key. -/
def AtKey (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (flags : Flags)
    (key : List UInt8) (m : Memory) (out : State) : Prop :=
  out.pc = coreRV64CheckInputScriptsBase + 258#64 ∧ ScriptRegs r out.regs ∧
    out.regs 8 = r 2 - 608#64 ∧
    Changes [(r 2 - 4848#64, 4848)] m out.mem ∧ ScriptSaved p lib cell r flags out.mem ∧
      Spells (r 2 - 608#64) key out.mem

set_option maxRecDepth 65536 in
/-- The function computes the key of the transaction. -/
theorem leads_scriptKey (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (cover : lib.Covers (CoreSha.library p)) (sha : Linked p hasherImage m)
    (hasher : Buffered m K.place secret) (short : secret.length < 2 ^ 32)
    (held : Shown p.readable 8 (K.place, 104))
    (clear : Apart (scriptStack r) (K.place, 104)) {u : Nat → Word} {mid : Memory}
    (regs : ScriptRegs r u) (changes : Changes [(r 2 - 752#64, 752)] m mid)
    (saved : ScriptSaved p lib cell r flags mid) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 162#64, u, mid⟩
      (AtKey p lib cell r flags (scriptKey secret tx flags) m) := by
  have stack := site.stack
  have place := site.place
  have object := site.object.object.shown
  have code := saved.code .checkInputScripts
  have vc := saved.place
  rw [place] at vc
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
  rv_run code
  rw [ite_eq_right (show ¬K.place + 32#64 = K.place + 96#64 by
    rw [BitVec.add_right_inj]; decide)]
  rv_run code
  rw [ite_eq_right (show ¬K.place + 64#64 = K.place + 96#64 by
    rw [BitVec.add_right_inj]; decide)]
  rv_run code
  rv_run code
  have refl : Changes [(r 2 - 608#64, 32), (r 2 - 224#64, 104)] mid mid := fun _ _ => rfl
  refine leads_pause (known := fun next =>
    Changes [(r 2 - 608#64, 32), (r 2 - 224#64, 104)] mid next ∧
    (∀ k < 13, readLE next (r 2 - 224#64 + BitVec.ofNat 64 (8 * k)) 8 =
      readLE m (K.place + BitVec.ofNat 64 (8 * k)) 8)) ⟨by region, ?_⟩ ?_
  · intro k lt
    interval_cases k <;> rv_fact
  rintro next ⟨stores, copied⟩
  have own : Span p.writable (r 2 - 224#64) 104 :=
    span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
  have zeros : Span p.writable (r 2 - 608#64) 32 :=
    span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
  have saved := saved.copied (changes_frozen (p := p) stores
    (List.forall_mem_cons.mpr ⟨zeros, List.forall_mem_singleton.mpr own⟩))
    (changes_copy stores (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩))
    (changes_copy stores (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩))
    (changes_copy stores (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩))
    (changes_copy stores (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩))
    (changes_copy stores (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩))
  have maskMid := saved.mask
  have framed : Frozen p m mid := changes_frozen (p := p) changes
    (List.forall_mem_singleton.mpr (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write))
  have keptNext : Frozen p m next := framed.trans (changes_frozen (p := p) stores
    (List.forall_mem_cons.mpr ⟨zeros, List.forall_mem_singleton.mpr own⟩))
  have tx' := site.object.frozen keptNext
  have copy : Buffered next (r 2 + 18446744073709551392#64) secret := by
    rw [show r 2 + 18446744073709551392#64 = r 2 - 224#64 by
      rw [BitVec.sub_eq_add_neg]; rfl]
    exact Buffered.moved hasher (argument_blocks (n := 13) (by decide) copied)
  have long : tx.wtxid.bytes.length = 32 := by rw [Hash256.bytes, Hash256.length_val]
  have text : Spells (r 10 + 89#64) tx.wtxid.bytes next := tx'.wtxid
  unfold scriptKey
  generalize tx.wtxid.bytes = wtxid at long text ⊢
  have code' := saved.code .checkInputScripts
  have keep := saved.host.keep
  have away : Apart (scriptStack r) (r 10, 128) :=
    apart_fixed site.object.object.2 stack.write (fun _ h => h) (fun _ h => h)
  set_option maxRecDepth 65536 in
  rv_call leads_hasherWrite cover (sha.frozen keptNext) (site := by constructor <;> rv_side)
    (al := 1) (prior := by simp only [↓readPut]; exact copy)
    (text := by simp only [↓readPut]; exact text) (length := long)
    (small := by omega) with q heap written ⟨copy, same⟩
  rv_run code'
  have mask : Spells (r 2 + 18446744073709550972#64) (flagBytes flags) heap := by
    refine spells_flags ?_
    rw [show r 2 + 18446744073709550972#64 = r 2 - 644#64 by
      rw [BitVec.sub_eq_add_neg]; rfl]
    exact (read_copied (changes_copy written (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_singleton.mpr (by region)⟩))).trans maskMid
  have four : (flagBytes flags).length = 4 := List.length_ofFn
  have code' := saved.code .checkInputScripts
  set_option maxRecDepth 65536 in
  rv_call leads_hasherWrite cover (sha.frozen keptNext) (site := by constructor <;> rv_side)
    (al := 1) (prior := by simp only [↓readPut]; exact copy)
    (text := by simp only [↓readPut]; exact mask) (length := four)
    (small := by rw [List.length_append]; omega) with q2 heap2 written2 ⟨copy2, same2⟩
  rv_run code'
  have code' := saved.code .checkInputScripts
  rv_call leads_hasherFinalize cover (sha.frozen keptNext) (site := by constructor <;> rv_side)
    (al := 1) (prior := by simp only [↓readPut]; exact copy2)
    with q3 heap3 written3 digest
  have later : Changes [(r 2 - 752#64 - 4096#64, 4096), (r 2 + 18446744073709551392#64, 104),
      (r 2 + 18446744073709551008#64, 32)] next heap3 := by region
  have result : Spells (r 2 - 608#64) (Sha256.sha256 (secret ++ wtxid ++ flagBytes flags))
      heap3 := by
    rw [show r 2 - 608#64 = r 2 + 18446744073709551008#64 by
      rw [BitVec.sub_eq_add_neg]; rfl]
    exact digest
  have total : Changes [(r 2 - 4848#64, 4848)] m heap3 := by region
  have frame : q3 8 = r 2 - 608#64 := by rv_fact
  refine .done ⟨rfl, regs.after (w := q3) (by rv_keeps), frame, total, ?_, result⟩
  refine saved.copied (frozen_inside later (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region, by region⟩) stack.write)
    (changes_copy later ?_) (changes_copy later ?_) (changes_copy later ?_)
    (changes_copy later ?_) (changes_copy later ?_) <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;>
    exact ⟨by region, by region, by region⟩


end BtcLean.Impl.ISA.RV64.Chain
