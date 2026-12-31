import CountDetBridge
import ShapeDet
set_option warningAsError true
namespace A396659Counting
open Matrix
variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem kernel_relabel (f : V → W) (hf : Function.Injective f) (t : V) (E : Fin 3 → V×V) :
    kernel3 (f t) (fun i => (f (E i).1,f (E i).2)) = kernel3 t E := by
  ext h k
  simp only [kernel3, Matrix.of_apply,hf.eq_iff]

theorem kernel_reorder (t : V) (E : Fin 3 → V×V) (p : Equiv.Perm (Fin 3)) :
    kernel3 t (E ∘ p) = (kernel3 t E).submatrix p p := by
  ext h k
  rfl

theorem kernel_det_reorder (t : V) (E : Fin 3 → V×V) (p : Equiv.Perm (Fin 3)) (x : ℚ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 t (E ∘ p)).det =
    ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 t E).det := by
  have H : (1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 t (E ∘ p) =
      ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 t E).submatrix p p := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.submatrix_apply,kernel_reorder]
    simp [Matrix.one_apply,p.injective.eq_iff]
  rw [H,Matrix.det_submatrix_equiv_self]

theorem kernel_det_relabel (f : V → W) (hf : Function.Injective f) (t : V) (E : Fin 3 → V×V) (x : ℚ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 (f t) (fun i => (f (E i).1,f (E i).2))).det =
    ((1 : Matrix (Fin 3) (Fin 3) ℚ) - x • kernel3 t E).det := by
  rw [kernel_relabel f hf]
#print axioms kernel_det_relabel
#print axioms kernel_det_reorder
end A396659Counting
